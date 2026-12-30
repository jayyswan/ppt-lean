#requires -Version 7.2
# Read pinned public source as text. No checkout, local cache or Lean execution.
# The default lists tree metadata only. See ../PLAN-gln-sections.md.
[CmdletBinding()]
param(
    [ValidateSet('Catalog','Outline','Source')]
    [string]$View = 'Catalog',
    [string[]]$Path,
    [switch]$Seed
)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$revision = '9924a353b78b2920c20fdf585ae0e302d6206451'
$trees = [ordered]@{
    SectionConjecture = @('350a575c163af53efb3851cb60d00dca5b8f87bc',145,1292588)
    PadicSection     = @('81a630b49b08ac4178badea71a3cfe3b2ff9d49e',233,2000056)
    ReciprocityLaw   = @('c43a30b762657c1b6be8b7f8882505470dc9afae',568,4225863)
}
if ($Seed -and $Path) { throw 'Choose -Seed or explicit -Path values.' }
if ($Seed) {
    $Path = @(
        'SectionConjecture/Statement/Main.lean'
        'SectionConjecture/CompletionReduction/Main.lean'
        'SectionConjecture/AlmostAllPlaces/Main.lean'
        'SectionConjecture/Statement/FunctionFields.lean'
        'SectionConjecture/ExtensionOfASection/Main.lean'
        'PadicSection/Statement.lean'
        'PadicSection/Composition.lean'
        'PadicSection/RationalPoint/Main.lean'
        'ReciprocityLaw/LocalToGlobal.lean'
        'ReciprocityLaw/LocalToGlobalMain.lean'
    )
}
if ($View -ne 'Catalog' -and !$Path) { throw 'Reading source needs -Seed or -Path.' }
if ($Path -and $Path.Count -gt 12) { throw 'Select at most 12 paths per batch.' }
$groups = @($trees.Keys)
if ($Path) {
    $groups = @($Path | ForEach-Object { ($_ -split '/',2)[0] } | Sort-Object -Unique)
}
$index = [Collections.Generic.Dictionary[string,object]]::new([StringComparer]::Ordinal)
foreach ($dir in $groups) {
    if ($dir -cnotin $trees.Keys) { throw "Outside the three pinned trees: $dir" }
    $id, $count, $size = $trees[$dir]
    $uri = "https://api.github.com/repos/constantterm/gln/git/trees/${id}?recursive=1"
    $data = Invoke-RestMethod -Uri $uri -TimeoutSec 30 -MaximumRetryCount 0
    if ($data.truncated -or $data.sha -cne $id) { throw "Incomplete or unexpected tree: $dir" }
    $files = @($data.tree | Where-Object { $_.type -eq 'blob' -and $_.path.EndsWith('.lean') })
    if ($files.Count -ne $count -or ($files | Measure-Object size -Sum).Sum -ne $size) {
        throw "Unexpected inventory: $dir"
    }
    foreach ($file in $files) {
        $key = "$dir/$($file.path)"
        $index.Add($key, [pscustomobject]@{Path=$key; Bytes=$file.size; Blob=$file.sha})
    }
}
if (!$Path) { $index.Values | Sort-Object Path; return }
$batch = @(foreach ($name in $Path) {
    if (!$index.ContainsKey($name)) { throw "Unknown path (case-sensitive): $name" }
    $index[$name]
})
if ($View -eq 'Catalog') { $batch; return }
$total = ($batch | Measure-Object Bytes -Sum).Sum
if ($total -gt 256KB) { throw "$total source bytes exceeds 256 KiB. Select fewer files." }
Write-Verbose "$($batch.Count) files, $total source bytes, $($groups.Count) tree requests."
$utf8 = [Text.UTF8Encoding]::new($false,$true)
foreach ($item in $batch) {
    $rel = 'AnabelianGeometry/' + $item.Path
    $uri = "https://raw.githubusercontent.com/constantterm/gln/$revision/$rel"
    $result = Invoke-WebRequest -Uri $uri -TimeoutSec 30 -MaximumRetryCount 0
    $bytes = $result.RawContentStream.ToArray()
    if ($bytes.Length -ne $item.Bytes) { throw "Length mismatch: $rel" }
    # Git's blob identifier is over a header followed by the unmodified file.
    $header = [Text.Encoding]::ASCII.GetBytes("blob $($item.Bytes)`0")
    $digest = [Security.Cryptography.SHA1]::HashData([byte[]]($header + $bytes))
    if ([Convert]::ToHexString($digest) -ne $item.Blob) { throw "Wrong Git blob: $rel" }
    "## $rel ($($item.Bytes) bytes)"
    $lines = $utf8.GetString($bytes) -split '\r?\n'
    for ($i = 0; $i -lt $lines.Count; $i++) {
        # Navigation only. This deliberately makes no claim to parse Lean.
        if ($View -eq 'Source' -or $lines[$i] -cmatch '^\s*(?:@\[.*?\]\s*)?(?:(?:public|private|protected|noncomputable|unsafe|meta|partial)\s+)*(?:import|namespace|theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque)\b') {
            '{0,5}  {1}' -f ($i+1),$lines[$i]
        }
    }
}
