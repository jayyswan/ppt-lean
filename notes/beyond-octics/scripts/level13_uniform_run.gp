\\ Driver for the uniform landing test. Run from a scratch directory:
\\   gp -q -s 2G < .../level13_uniform_run.gp
\\ then  py -I .../level13_macaulay.py level13_eqs_w4.txt 12   (and w6 with 11).
\\ Takes about 2.5 minutes for w = 4, 6, 8; the w = 8 file is 1.5 MB.
read("C:/dev/Powerpoint/lean/pptc/notes/beyond-octics/scripts/level13_uniform.gp");
foreach([4, 6, 8], w, my(fn = Str("level13_eqs_w", w, ".txt"));
  system(Str("rm -f ", fn)); exporteqs(w, 1000003, 7, fn); print("w=", w, " written to ", fn));
