"""emfparse: minimal EMF / EMF+ record dissector for the picture-fill probes.

`dissect(data)` returns a dict with the classic EMF record counts, the EMF+ record counts
(from inside EMR_COMMENT "EMF+" records), the EMF+ object kinds (brush type, image type) and
the decoded EMF+ paths (point lists in EMF+ world units) so a warped curve can be recovered.
Only what the probes need is decoded; everything else is counted by number.
"""
import struct

EMR = {1: "HEADER", 14: "EOF", 21: "SETMITERLIMIT", 27: "MOVETOEX", 33: "SAVEDC", 34: "RESTOREDC",
       35: "SETWORLDTRANSFORM", 36: "MODIFYWORLDTRANSFORM", 37: "SELECTOBJECT", 38: "CREATEPEN",
       39: "CREATEBRUSHINDIRECT", 40: "DELETEOBJECT", 54: "LINETO", 59: "BEGINPATH", 60: "ENDPATH",
       61: "CLOSEFIGURE", 62: "FILLPATH", 63: "STROKEANDFILLPATH", 64: "STROKEPATH",
       67: "SELECTCLIPPATH", 70: "COMMENT", 75: "EXTSELECTCLIPRGN", 76: "BITBLT", 77: "STRETCHBLT",
       80: "SETDIBITSTODEVICE", 81: "STRETCHDIBITS", 85: "POLYBEZIER16", 86: "POLYGON16",
       87: "POLYLINE16", 88: "POLYBEZIERTO16", 89: "POLYLINETO16", 91: "POLYPOLYGON16",
       95: "EXTCREATEPEN", 98: "SETICMMODE", 114: "ALPHABLEND", 115: "SETLAYOUT", 116: "TRANSPARENTBLT"}

EMFP = {0x4001: "Header", 0x4002: "EndOfFile", 0x4003: "Comment", 0x4004: "GetDC", 0x4008: "Object",
        0x4009: "Clear", 0x400A: "FillRects", 0x400B: "DrawRects", 0x400C: "FillPolygon",
        0x400D: "DrawLines", 0x400E: "FillEllipse", 0x400F: "DrawEllipse", 0x4013: "FillRegion",
        0x4014: "FillPath", 0x4015: "DrawPath", 0x4016: "FillClosedCurve", 0x4018: "DrawCurve",
        0x4019: "DrawBeziers", 0x401A: "DrawImage", 0x401B: "DrawImagePoints", 0x401C: "DrawString",
        0x401E: "SetAntiAliasMode", 0x401F: "SetTextRenderingHint", 0x4021: "SetInterpolationMode",
        0x4022: "SetPixelOffsetMode", 0x4024: "SetCompositingQuality", 0x4025: "Save",
        0x4026: "Restore", 0x4027: "BeginContainer", 0x4028: "BeginContainerNoParams",
        0x4029: "EndContainer", 0x402A: "SetWorldTransform", 0x402B: "ResetWorldTransform",
        0x402C: "MultiplyWorldTransform", 0x402D: "TranslateWorldTransform",
        0x402E: "ScaleWorldTransform", 0x402F: "RotateWorldTransform", 0x4030: "SetPageTransform",
        0x4031: "ResetClip", 0x4032: "SetClipRect", 0x4033: "SetClipPath", 0x4034: "SetClipRegion",
        0x4035: "OffsetClip", 0x4038: "SerializableObject", 0x4039: "SetTSGraphics",
        0x403A: "SetTSClip"}
OBJ = {1: "Brush", 2: "Pen", 3: "Path", 4: "Region", 5: "Image", 6: "Font", 7: "StringFormat",
       8: "ImageAttributes", 9: "CustomLineCap"}
BRUSH = {0: "Solid", 1: "Hatch", 2: "Texture", 3: "PathGradient", 4: "LinearGradient"}
IMAGE = {1: "Bitmap", 2: "Metafile"}


def _path(d):
    """EmfPlusPath object -> list of (x, y, type) with type 0 start, 1 line, 3 bezier (+flags)."""
    _ver, n, flags = struct.unpack_from("<III", d, 0)
    off = 12
    if flags & 0x0800:      # R: relative, not used by PowerPoint
        return None
    if flags & 0x4000:      # C: int16 points
        pts = [struct.unpack_from("<hh", d, off + 4 * i) for i in range(n)]; off += 4 * n
    else:
        pts = [struct.unpack_from("<ff", d, off + 8 * i) for i in range(n)]; off += 8 * n
    types = d[off:off + n]
    return [(float(x), float(y), t) for (x, y), t in zip(pts, types)]


def dissect(data, keep_paths=True):
    out = dict(emf={}, emfp={}, objects=[], paths=[], images=[], transforms=[])
    pos = 0
    while pos + 8 <= len(data):
        typ, size = struct.unpack_from("<II", data, pos)
        if size < 8: break
        name = EMR.get(typ, str(typ))
        out["emf"][name] = out["emf"].get(name, 0) + 1
        if typ == 70 and data[pos + 12:pos + 16] == b"EMF+":
            blen = struct.unpack_from("<I", data, pos + 8)[0]
            q, end = pos + 16, pos + 12 + blen
            while q + 12 <= end:
                t, fl, sz, dsz = struct.unpack_from("<HHII", data, q)
                if sz < 12: break
                nm = EMFP.get(t, hex(t))
                out["emfp"][nm] = out["emfp"].get(nm, 0) + 1
                body = data[q + 12:q + 12 + dsz]
                if t == 0x4008:
                    ot = (fl >> 8) & 0x7F
                    desc = dict(kind=OBJ.get(ot, ot), id=fl & 0xFF, cont=bool(fl & 0x8000))
                    if fl & 0x8000: body = body[4:]   # continued object: total size first
                    if ot == 1 and len(body) >= 8:
                        desc["brush"] = BRUSH.get(struct.unpack_from("<I", body, 4)[0])
                        if desc["brush"] == "Texture" and len(body) > 16:
                            # BrushData: flags, wrap, [transform], image object
                            bfl = struct.unpack_from("<I", body, 8)[0]
                            o = 16 + (24 if bfl & 0x02 else 0)
                            if len(body) >= o + 8:
                                desc["image"] = IMAGE.get(struct.unpack_from("<I", body, o + 4)[0])
                    elif ot == 5 and len(body) >= 8:
                        it = struct.unpack_from("<I", body, 4)[0]
                        desc["image"] = IMAGE.get(it, it)
                        if it == 1 and len(body) >= 28:
                            w, h = struct.unpack_from("<ii", body, 8)
                            desc["px"] = (w, h)
                        if it == 2 and len(body) >= 16:
                            desc["mftype"], desc["mfsize"] = struct.unpack_from("<II", body, 8)
                            out["images"].append(body[16:16 + desc["mfsize"]])
                    elif ot == 3 and keep_paths and not (fl & 0x8000):
                        p = _path(body)
                        if p: out["paths"].append(p); desc["npts"] = len(p)
                    out["objects"].append(desc)
                elif t in (0x402A, 0x402C):
                    out["transforms"].append((nm, struct.unpack_from("<6f", body, 0)))
                q += sz
        pos += size
    return out


def summary(d):
    objs = {}
    for o in d["objects"]:
        k = o["kind"] + ("/" + o["brush"] if "brush" in o else "") + \
            ("/" + str(o["image"]) if "image" in o else "")
        objs[k] = objs.get(k, 0) + 1
    return dict(emf=d["emf"], emfp=d["emfp"], objects=objs,
                path_sizes=[len(p) for p in d["paths"]],
                bitmaps=[o.get("px") for o in d["objects"] if o.get("image") == "Bitmap"],
                nested_metafiles=len(d["images"]))
