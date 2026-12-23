"""Probe P5a: can a Microsoft Graph chart object be embedded (Insert > Object) and what does it expose?
COM creates the object for observation only. Own presentation; takes the screen."""
import time, ctypes, sys
try: ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception: pass
from warplab import Lab
lab = Lab(visible=True)
try:
    lab.p.Windows(1).Activate(); lab.p.Windows(1).WindowState = 3; time.sleep(1)
    for cls in ("MSGraph.Chart.8", "MSGraph.Chart", "MSGraph.Application.8"):
        try:
            sh = lab.s.Shapes.AddOLEObject(100, 100, 400, 300, ClassName=cls)
            print("created", cls, "type", sh.Type, "progid", sh.OLEFormat.ProgID); break
        except Exception as e:
            print("fail", cls, repr(e)[:150])
    time.sleep(2)
    try:
        ob = sh.OLEFormat.Object
        print("object", ob)
        print("dir", [d for d in dir(ob)][:40])
    except Exception as e:
        print("no object access", repr(e)[:200])
finally:
    lab.close()
