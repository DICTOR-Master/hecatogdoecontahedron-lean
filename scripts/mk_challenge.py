#!/usr/bin/env python3
"""Write Challenge.lean and Solution.lean from the Lean sources of this repository (DictoHeptahedra/, DictoNesting/,
Grp7/).

Every definition and every theorem statement is copied from the source file named in the comment before its group,
character for character, except that the long coordinate lists (`![...]`) are re-wrapped onto fewer lines (line breaks
only). The source namespaces DictoHeptahedraProof, DictoNesting, Grp7, Grp7.Rec009 and Grp7.Rec009b all become
Hecatogdoecontahedron. Challenge.lean proves nothing (each proof is `sorry`); Solution.lean is the same text with each
proof taken from the sources.
Run from the repository root: python3 scripts/mk_challenge.py
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

STOPS = ("/--", "/-!", "lemma ", "theorem ", "def ", "noncomputable ", "abbrev ", "instance ", "set_option ",
         "end ", "namespace ", "open ", "section", "@[", "variable ")
WIDTH = 118


def block(fname, name):
    """The docstring and text of the declaration `name` in fname: up to the next blank line or declaration."""
    lines = (ROOT / fname).read_text(encoding="utf-8").split("\n")
    pat = re.compile(r"^(noncomputable )?(def|abbrev|theorem|lemma) " + re.escape(name) + r"[ :{(]")
    for i, line in enumerate(lines):
        if pat.match(line):
            start = i
            if lines[i - 1].rstrip().endswith("-/"):
                j = i - 1
                while not lines[j].startswith("/-"):
                    j -= 1
                if lines[j].startswith("/--"):
                    start = j
            end = i + 1
            while end < len(lines) and lines[end].strip() != "" and not lines[end].startswith(STOPS):
                end += 1
            return lines[start:end]
    raise SystemExit(f"{name} not found in {fname}")


def wrap(text):
    """Re-wrap one definition whose body is a long list: join its lines, then break after a comma when a line passes
    WIDTH characters (line breaks only; Lean ignores them inside brackets)."""
    flat = " ".join(part.strip() for part in text)
    out, line = [], ""
    for tok in re.split(r"(?<=,) ", flat):
        cand = tok if not line else line + " " + tok
        if line and len(cand) > WIDTH:
            out.append(line)
            line = "  " + tok
        else:
            line = cand
    out.append(line)
    return out


def data(fname, name):
    """A data definition (docstring kept as is, body re-wrapped)."""
    lines = block(fname, name)
    k = next(i for i, ln in enumerate(lines) if ln.startswith(("def ", "noncomputable def ")))
    return lines[:k] + wrap(lines[k:])


def statement(fname, name):
    """Docstring and statement of theorem `name` (up to `:=`), without its proof."""
    text = "\n".join(block(fname, name))
    head, sep, _ = text.partition(" :=")
    if not sep:
        raise SystemExit(f"no := in {name}")
    return head


ZPHI, BASIC, SPHERE = "DictoHeptahedra/ZPhi.lean", "DictoNesting/Basic.lean", "Grp7/Sphere.lean"
ST = {s: f"DictoNesting/Cycle/St_{s}.lean" for s in ["h", "ti", "rti", "jti", "o", "ico", "id", "rt", "ip3"]}
STEPS, R009, R009B = "DictoNesting/Cycle/Steps.lean", "Grp7/Rec009.lean", "Grp7/Rec009b.lean"
FACES, R009C, R009V = "Grp7/Faces.lean", "Grp7/Rec009c.lean", "Grp7/Rec009v.lean"

# (theorem, source file, library name)
THMS = [
    ("h_two", ST["h"], "DictoNesting.h_two"),
    ("rti_two", ST["rti"], "DictoNesting.rti_two"),
    ("jti_two", ST["jti"], "DictoNesting.jti_two"),
    ("polar_h", R009B, "Grp7.Rec009b.polar_h"),
    ("polar_o", R009B, "Grp7.Rec009b.polar_o"),
    ("o_scaled", R009B, "Grp7.Rec009b.o_scaled"),
    ("face_counts", R009, "Grp7.Rec009.face_counts"),
    ("midsphere_touch", R009B, "Grp7.Rec009b.midsphere_touch"),
    ("midsphere_cuts", R009B, "Grp7.Rec009b.midsphere_cuts"),
    ("o_corners", R009B, "Grp7.Rec009b.o_corners"),
    ("h_not_in_o", R009B, "Grp7.Rec009b.h_not_in_o"),
    ("o_not_in_int_h", R009B, "Grp7.Rec009b.o_not_in_int_h"),
    ("ti_edges_real", R009B, "Grp7.Rec009b.ti_edges_real"),
    ("ti_midsphere", R009B, "Grp7.Rec009b.ti_midsphere"),
    ("o_mid_real", R009B, "Grp7.Rec009b.o_mid_real"),
    ("rti_mid_real", R009B, "Grp7.Rec009b.rti_mid_real"),
    ("core_real", R009B, "Grp7.Rec009b.core_real"),
    ("hull_real", R009B, "Grp7.Rec009b.hull_real"),
    ("polar_core", R009B, "Grp7.Rec009b.polar_core"),
    ("face_counts_o", R009B, "Grp7.Rec009b.face_counts_o"),
    ("face_counts_rti", R009B, "Grp7.Rec009b.face_counts_rti"),
    ("face_counts_jti", R009B, "Grp7.Rec009b.face_counts_jti"),
    ("o_subset_rti", STEPS, "DictoNesting.o_subset_rti"),
    ("rti_subset_ti", STEPS, "DictoNesting.rti_subset_ti"),
    ("ti_subset_h", STEPS, "DictoNesting.ti_subset_h"),
    ("h_subset_jti", STEPS, "DictoNesting.h_subset_jti"),
]
THMS += [(n, R009C, "Grp7.Rec009c." + n) for n in ["h_faces", "h_shapes", "o_faces", "o_shapes", "rti_faces",
                                                    "rti_shapes", "jti_faces", "jti_shapes", "ico_subset_id",
                                                    "id_subset_o'", "jti_subset_rt'", "rt_subset_ip3", "ip3_scaled"]]
THMS += [(n, R009V, "Grp7.Rec009v." + n) for n in ["volume_h", "volume_o", "volume_core", "volume_hull",
                                                    "volume_compound"]]

HEADER = '''/-!
# The DICTO Hecatogdoecontahedron: the Hecatodihedron and the Ogdoecontahedron as one self-dual compound

**Informal statement.** Exact numbers `a + bφ` (`φ = gold`, the golden ratio) are pairs of integers (`ZP`, `ev`), exact
vectors are triples of them (`ZV`, `evV`); points of space are `Fin 3 → ℝ`, with dot product `rdot` and squared length
`rsq`. `faceSolid a b` is the solid `{x | a i · x ≤ b i for all i}` (`fLin`), `cornerSolid p` the convex hull of the
corners `p j`; `polarIn ρ S = {x | y · x ≤ ρ for every y ∈ S}` is the polar of `S` in the sphere `|x|² = ρ`.

The frame is the golden cycle's (DICTO, Vajrayana and Progenitors): coordinates are the paper's times 228. The solids:
`H`, the DICTO Hecatodihedron (corners `hP`, 80; face planes `hA`, `hB`, 102); `TI`, the truncated icosahedron of the
Spheres of Dharma (corners `tiP`); `rTI`, the rectified truncated icosahedron (corners `rtiP`, planes `rtiA`, `rtiB`);
`jtI`, the joined truncated icosahedron, i.e. the rhombic enneacontahedron (corners `jtiP`, planes `jtiA`, `jtiB`); the
golden cycle's `O` (corners `oP`). The midsphere is `|x|² = r2 = 342²` (the paper's sphere of squared radius `9/4`);
`qc` are the poles `r2 a / b` of `H`'s face planes; `O = cornerSolid qc`, the DICTO Ogdoecontahedron at the compound's
size. `e1 e`, `e2 e` (`e < 90`) are pairs of corners of `TI` and `tiMid e` their midpoint; `nOn i` counts the corners of
`H` on its face plane `i`, `nOnO`, `nOnR`, `nOnJ` those of `O`, `rTI`, `jtI` on their face planes.

1. `h_two`, `rti_two`, `jti_two`: `H`, `rTI` and `jtI` are both the hull of their corners and the solid of their planes.
2. `polar_h`, `polar_o`: **the polar of `H` in the midsphere is `O`, and the polar of `O` is `H`** (the compound is
   self-dual); `o_scaled`: `O` is `(6 − 3φ)` times the golden cycle's `O`.
3. `face_counts`: of `H`'s 102 face planes 60 hold three corners, 30 four, 12 five.
4. `midsphere_touch`: **the midsphere touches the 90 faces of `H` with three or four corners**: for each such face plane
   `i`, the pole `qc i` lies in `H` on that plane and on the sphere, every other point of the plane lies outside the
   sphere, and the ball `|x|² ≤ r2` lies on `H`'s side of the plane. `midsphere_cuts`: each of the 12 five-cornered face
   planes has points of the open ball beyond it.
5. `o_corners`: each corner of `O` lies either on the midsphere, in `H` and on a face plane of `H` (90, `o_mid_real`), or
   beyond the midsphere and outside `H`; `h_not_in_o`: no corner of `H` lies in `O`; `o_not_in_int_h`: no corner of `O`
   lies in the interior of `H`.
6. `ti_edges_real`: the 90 pairs `(e1 e, e2 e)` are exactly the pairs of distinct corners of `TI` at the least distance
   (its edges); `ti_midsphere`: all corners of `TI` are at one distance from the centre, every edge midpoint is on the
   midsphere and every point of each edge line is on or outside it; `o_mid_real`: **the corners of `O` on the midsphere
   are exactly the 90 edge midpoints of `TI`**, the other corners lie beyond it; `rti_mid_real`: the corners of `rTI`
   are exactly the same 90 midpoints, all on the midsphere.
7. `core_real`: **`H ∩ O = rTI`**; `hull_real`: **the convex hull of `H ∪ O` is `jtI`**; `polar_core`: the polar of `rTI`
   in the midsphere is `jtI`.
8. `face_counts_o`: of `O`'s 80 face planes (`hP j · x ≤ r2`) 20 hold six corners and 60 four; `face_counts_rti`: of
   `rTI`'s 92, 12 hold five, 20 six, 60 three; `face_counts_jti`: each of `jtI`'s 90 holds four.
9. `o_subset_rti`, `rti_subset_ti`, `ti_subset_h`, `h_subset_jti`, with `ico_subset_id`, `id_subset_o'`,
   `jti_subset_rt'`, `rt_subset_ip3`: the golden cycle `I ⊂ ID ⊂ O ⊂ rTI ⊂ TI ⊂ H ⊂ jtI ⊂ RT ⊂ I·φ³` (corners `icoP`,
   `idP`, `oP`, …, `rtP`, `ip3P`), whose core and hull are the classical compound's and this one's; `ip3_scaled`: its
   last station is the first `φ³ = 1 + 2φ` times larger.
10. Faces (`hF`, `oF`, `rtiF`, `jtiF` list each face plane's corners; `onCount` counts the corners on a plane, `isEdge`
   says two corners share two face planes, `cyc f k` is the `k`-th side of the list, `sideF`, `diagF` the squared side
   and short diagonal; `oB` the right-hand sides `r2` of `O`'s planes): `h_faces`, `o_faces`, `rti_faces`, `jti_faces`:
   each list has no repeats, holds exactly the corners on its plane, and runs round the face (consecutive corners share an
   edge); `h_shapes`: `H` has regular pentagons (equal sides and diagonals), rhombi and isosceles triangles; `o_shapes`:
   **`O` has regular hexagons (equal sides and short diagonals) and kites** (two pairs of equal adjacent sides, unequal);
   `rti_shapes`: `rTI` has regular pentagons, regular hexagons and isosceles triangles; `jti_shapes`: **`jtI` has 30
   rhombi and 60 kites that are not rhombi**, so Table 1's "90 rhombi" for the hull holds only combinatorially (as in the
   rhombic enneacontahedron).
11. Volumes (Table 1's caption: "volumes float"), exact, in the paper's units (the solids scaled by `1/228`):
   `volume_h`: **`H` has volume `(189√5 − 365)/4`** ≈ 14.4042; `volume_o`: **`O`, `(1395√5 − 1125)/152`** ≈ 13.1205;
   `volume_core`: **the core `rTI`, `(73√5 − 60)/8`** ≈ 12.9041; `volume_hull`: **the hull `jtI`, `(1800√5 − 3465)/38`**
   ≈ 14.7348; `volume_compound`: **the compound `H ∪ O`, `(7190√5 − 13855)/152`** ≈ 14.6206.

Not stated here: the reports of where the compound was searched for (Section 3, sources rather than mathematics).

**Sources.** DICTO, *The DICTO Hecatogdoecontahedron* (paper #34a), Zenodo, version 2, doi:10.5281/zenodo.23483440
(concept doi:10.5281/zenodo.23430868): Abstract, Section 1 and Table 1, Section 2. The DICTO Hecatodihedron, the DICTO
Ogdoecontahedron, their pairing and the name are DICTO's; compounds of a solid with its polar, the rectified truncated
icosahedron and the rhombic enneacontahedron are classical. Every definition and statement is copied from the Lean
sources by `scripts/mk_challenge.py` (namespaces renamed, coordinate lists re-wrapped); the comment before each group
names its file. The Lean code was written with Claude (Anthropic).
-/'''


def build(solution):
    out = ["module", "", "public import Mathlib"]
    if solution:
        out += ["public import DictoNesting.Cycle.Steps", "public import Grp7.Rec009b", "public import Grp7.Rec009c",
                "public import Grp7.Rec009v"]
    out += ["", "@[expose] public section", "", HEADER, "", "namespace Hecatogdoecontahedron", "",
            "open Set", "open scoped Pointwise", "", "variable {m n : ℕ}", ""]
    out += ["-- from ZPhi.lean", ""]
    for nm in ["ZP", "ZV", "zpAdd", "zpSub", "zpMul", "zvAdd", "zvSub", "zvSmul", "zvDot", "gold", "ev", "evV", "fLin"]:
        out += block(ZPHI, nm)
    out += ["", "-- from Basic.lean", ""]
    for nm in ["faceSolid", "cornerSolid"]:
        out += block(BASIC, nm)
    out += ["", "-- from Sphere.lean", ""]
    for nm in ["rdot", "rsq", "polarIn"]:
        out += block(SPHERE, nm)
    for s, names in [("h", ["hP", "hA", "hB"]), ("ti", ["tiP"]), ("rti", ["rtiP", "rtiA", "rtiB"]),
                     ("jti", ["jtiP", "jtiA", "jtiB"]), ("o", ["oP"]), ("ico", ["icoP"]), ("id", ["idP"]),
                     ("rt", ["rtP"]), ("ip3", ["ip3P"])]:
        out += ["", f"-- from St_{s}.lean", ""]
        for nm in names:
            out += data(ST[s], nm)
    out += ["", "-- from Rec009.lean", ""]
    for nm in ["r2", "qc", "e1", "e2"]:
        out += data(R009, nm)
    for nm in ["tiE", "nOn"]:
        out += block(R009, nm)
    out += ["", "-- from Rec009b.lean", ""]
    for nm in ["tiMid", "tiR", "nOnO", "nOnR", "nOnJ"]:
        out += block(R009B, nm)
    out += ["", "-- from Faces.lean", ""]
    for nm in ["onCount", "isEdge", "cyc", "sideF", "diagF"]:
        out += block(FACES, nm)
    out += ["", "-- from Rec009c.lean", ""]
    for nm in ["hF", "oF", "rtiF", "jtiF"]:
        out += data(R009C, nm)
    out += block(R009C, "oB")
    out.append("")
    for nm, fname, lib in THMS:
        out.append(f"-- from {fname.split('/')[-1]}")
        out.append(statement(fname, nm) + " := by")
        out.append(f"  exact {lib}" if solution else "  sorry")
        out.append("")
    out += ["end Hecatogdoecontahedron", ""]
    return "\n".join(out)


if __name__ == "__main__":
    (ROOT / "Challenge.lean").write_text(build(False), encoding="utf-8")
    (ROOT / "Solution.lean").write_text(build(True), encoding="utf-8")
