# Screen the public Git tree at a pinned revision. Reads names only.
# A truncated subtree must be split, otherwise entire topics disappear.
param(
    [string]$MatchName = 'Schanuel|Zilber|Transcenden|TransDegree|AlgebraicIndep|PeriodConject|PeriodTheorem|PeriodRelation|PeriodIdentity|PeriodDomain|PeriodPair|PeriodMatrix|ExponentialMotiv|SixExponential|FourExponential|EulerGamma|EulerConstant|EulerMascheroni|GammaFunction|GammaValue|Digamma|BetaFunction|Bessel|Hypergeom|Clausen|Appell|Pfaff|AGM\b|GeometricMean|Lemnisc|Weierstrass|Elliptic(Integr|Func|Log|Div|Tors|Period)|Jacobi(Theta|Func|Form|Sum|Triple)|Theta(Null|Func|Series|Const)|Modular(Equation|Polynomial|Unit|Lambda)|SingularModul|DivisionPolyn|TorsionPoint|ComplexMultipl|Uniformi[sz]ation|Chebotarev|TateShaf|Iwasawa|Heegner|BirchSwinn|Solvabl|TotallyReal|HilbertIrred|WeakApproxim|Grunwald|Resolvent|Trinomial|RootExtraction|ConstructibleNum|RealClosed|PseudoReal|AnalyticSubgroup|LinearFormsInLog|LinearIndependenceOfLog|AbelianIntegral|Vojta|Mordell|UnlikelyInter|ArtinLFunc|RiemannZeta|SpecialValues|ZetaValues|LValues|KroneckerLimit|Polylog|EllipticDil|DedekindEta|DedekindZeta|RealRoot|HasseMinkowski|LocalGlobalPrinciple|KummerTheory|AbelianExtension|RadicalExtension|AlmostIntegral|AlgebraicSolution|DifferentialGalois|DifferentialAlgebra|PicardFuchs|MonodromyFinite|FiniteMonodromy|NestedRadical|LambertW|SiegelShidlov|Lindemann|Gelfond|Schneider|BakerTheorem'
)
$ErrorActionPreference = 'Stop'
$revision = '9924a353b78b2920c20fdf585ae0e302d6206451'
$trees = 'https://api.github.com/repos/constantterm/gln/git/trees/'
function Read-GlnIndex([string]$Id, [string]$Prefix) {
    $suffix = if ($Prefix) { '?recursive=1' } else { '' }
    $data = Invoke-RestMethod -Uri ($trees + $Id + $suffix) -TimeoutSec 90 -MaximumRetryCount 2
    if ($data.truncated -or !$Prefix) {
        if ($data.truncated) {
            $data = Invoke-RestMethod -Uri ($trees + $Id) -TimeoutSec 60
            if ($data.truncated) { throw "Incomplete index at $Prefix" }
        }
        foreach ($item in $data.tree) {
            if ($item.type -eq 'tree') { Read-GlnIndex $item.sha ($Prefix + $item.path + '/') }
            elseif ($item.path.EndsWith('.lean')) { $Prefix + $item.path }
        }
    } else {
        foreach ($item in $data.tree) {
            if ($item.path.EndsWith('.lean')) { $Prefix + $item.path }
        }
    }
}
$entries = @(Read-GlnIndex $revision '')
if ($entries -cnotcontains 'Challenge.lean') { throw 'Missing separate comparator challenge' }
$paths = $entries -cne 'Challenge.lean'
if ($paths.Count -ne 129496) { throw "Unexpected file count $($paths.Count)" }
$counts = @{}
foreach ($path in $paths) {
    $counts[($path -split '/', 3)[0..1] -join '/']++
}
$counts.GetEnumerator() | Sort-Object Name | ForEach-Object { "# $($_.Name) $($_.Value)" }
# Index all small polyvalent libraries, then match names across the rest.
$paths -match ('^ForMathlib/|^PCurvature/|^ZilberPink/|^Results/|' + $MatchName)
