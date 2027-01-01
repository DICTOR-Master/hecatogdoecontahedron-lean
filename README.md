# The DICTO Hecatogdoecontahedron: the Hecatodihedron and the Ogdoecontahedron as one self-dual compound (Lean 4 + Mathlib)

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000189.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000189)

A Lean 4 / Mathlib formalisation of the exact results of **DICTO's paper *The DICTO Hecatogdoecontahedron*** (paper
#34a, Zenodo, version 2, DICTO DOI: 10.5281/zenodo.23483440; concept DOI 10.5281/zenodo.23430868): the DICTO
Hecatodihedron `H` (102 faces, 80 corners) and its polar in the midsphere of the truncated icosahedron, the DICTO
Ogdoecontahedron `O` (80 faces, 102 corners), form a **self-dual compound**; **the midsphere touches the 90 rhombi and
triangles of `H`**; the 90 corners of `O` on the midsphere are exactly the 90 edge midpoints of the truncated
icosahedron; no corner of `H` lies in `O` and no corner of `O` in the interior of `H`; the common core `H ∩ O` is the
rectified truncated icosahedron and the hull of both the joined truncated icosahedron (the rhombic enneacontahedron),
the core's polar; with the corner and face counts and the face shapes of Table 1, **the exact volumes** of `H`, `O`,
the core, the hull and the compound (float in the paper), and the golden cycle's stations `O ⊂ rTI ⊂ TI ⊂ H ⊂ jtI` of
Section 2.

Author and maintainer: DICTO. The Lean code was written with Claude (Anthropic), as declared in formalization.yaml.

## The theorems

Exact numbers `a + bφ` (φ the golden ratio, `gold`) are pairs of integers (`ZP`, evaluated by `ev`), exact vectors are
triples of them (`ZV`, `evV`). Points of space are `Fin 3 → ℝ`, with dot product `rdot` and squared length `rsq`. A
solid is `faceSolid a b = {x | a i · x ≤ b i for all i}` (the solution set of its exact face inequalities) or
`cornerSolid p`, the convex hull of its exact corners; `polarIn ρ S = {x | y · x ≤ ρ for all y ∈ S}` is the polar of `S`
in the sphere `|x|² = ρ` about the centre.

The coordinates are those of DICTO's golden cycle (Vajrayana, Progenitors): the paper's coordinates times 228. `H` has
corners `hP` and face planes `hA`, `hB`; `TI`, the truncated icosahedron of the Spheres of Dharma, corners `tiP`;
`rTI` corners `rtiP` and planes `rtiA`, `rtiB`; `jtI` corners `jtiP` and planes `jtiA`, `jtiB`; the golden cycle's
Ogdoecontahedron corners `oP`. The midsphere is `|x|² = r2 = 342²` (the paper's squared radius `9/4`), `qc i` is the
pole `r2 a / b` of face plane `i` of `H`, and `O = cornerSolid qc`. The compared theorems (namespace
`Hecatogdoecontahedron`):

| Lean | statement |
|---|---|
| `h_two`, `rti_two`, `jti_two` | `H`, `rTI`, `jtI` are both the solid of their face planes and the hull of their corners |
| `polar_h` | the polar of `H` in the midsphere is `O` |
| `polar_o` | the polar of `O` in the midsphere is `H`: the compound is self-dual |
| `o_scaled` | `O` is `(6 − 3φ)` times the golden cycle's Ogdoecontahedron |
| `face_counts` | of `H`'s 102 face planes, 60 hold exactly three corners, 30 four and 12 five |
| `midsphere_touch` | for each face plane `i` of `H` with three or four corners: the pole `qc i` lies in `H`, on the plane and on the midsphere; every point of the plane is on or outside the midsphere, and only `qc i` is on it; the ball `|x|² ≤ r2` lies on `H`'s side of the plane |
| `midsphere_cuts` | each face plane of `H` with five corners has points of the open ball beyond it |
| `o_corners` | each corner of `O` lies either on the midsphere, in `H` and on a face plane of `H`, or beyond the midsphere and outside `H` |
| `h_not_in_o` | no corner of `H` lies in `O` |
| `o_not_in_int_h` | no corner of `O` lies in the interior of `H` |
| `ti_edges_real` | the 90 listed pairs of corners of `TI` are at squared distance `tiE`, no two distinct corners are nearer, and every pair at that distance is listed (the edges of `TI`) |
| `ti_midsphere` | the corners of `TI` are all at one distance from the centre; every edge midpoint `tiMid e` is on the midsphere; every point of each edge line is on or outside it |
| `o_mid_real` | the corners of `O` on the midsphere are exactly the 90 edge midpoints of `TI`; the others lie beyond it; 90 corners lie on it |
| `rti_mid_real` | the corners of `rTI` are exactly the 90 edge midpoints of `TI`, all on the midsphere |
| `core_real` | `H ∩ O = rTI` |
| `hull_real` | the convex hull of `H ∪ O` is `jtI` |
| `polar_core` | the polar of `rTI` in the midsphere is `jtI` |
| `face_counts_o` | of `O`'s 80 face planes `hP j · x ≤ r2`, 20 hold six corners and 60 four |
| `face_counts_rti` | of `rTI`'s 92 face planes, 12 hold five corners, 20 six and 60 three |
| `face_counts_jti` | each of `jtI`'s 90 face planes holds four corners |
| `o_subset_rti`, `rti_subset_ti`, `ti_subset_h`, `h_subset_jti` | the golden cycle's stations `O ⊂ rTI ⊂ TI ⊂ H ⊂ jtI` (the cycle's `O`, at its own size) |
| `ico_subset_id`, `id_subset_o'`, `jti_subset_rt'`, `rt_subset_ip3`, `ip3_scaled` | the rest of the cycle `I ⊂ ID ⊂ O`, `jtI ⊂ RT ⊂ I·φ³`; the last station is the first `φ³ = 1 + 2φ` times larger |
| `h_faces`, `o_faces`, `rti_faces`, `jti_faces` | each face plane's corner list (`hF`, `oF`, `rtiF`, `jtiF`) has no repeats, holds exactly the corners on the plane (`onCount`) and runs round the face (consecutive corners share two face planes, `isEdge`) |
| `h_shapes` | `H`: regular pentagons (equal sides `sideF` and diagonals `diagF`), rhombi, isosceles triangles |
| `o_shapes` | `O`: regular hexagons (equal sides and short diagonals) and kites (two unequal pairs of equal adjacent sides) |
| `rti_shapes` | `rTI`: regular pentagons, regular hexagons, isosceles triangles |
| `jti_shapes` | `jtI`: 30 rhombi and 60 kites that are not rhombi |
| `volume_h` | the volume of `H` (scaled by `1/228` to the paper's units) is `(189√5 − 365)/4` ≈ 14.4042 |
| `volume_o` | the volume of `O` is `(1395√5 − 1125)/152` ≈ 13.1205 |
| `volume_core` | the volume of the core `rTI` is `(73√5 − 60)/8` ≈ 12.9041 |
| `volume_hull` | the volume of the hull `jtI` is `(1800√5 − 3465)/38` ≈ 14.7348 |
| `volume_compound` | the volume of the compound `H ∪ O` is `(7190√5 − 13855)/152` ≈ 14.6206 |

## Correspondence with the paper

| Paper #34a | Lean (`Challenge.lean`, namespace `Hecatogdoecontahedron`) |
|---|---|
| Abstract, §1: `H` reciprocated in the midsphere is `O` at its compound size; the compound is self-dual | `polar_h`, `polar_o`, `o_scaled` |
| §1: the midsphere "touches H's 90 rhombi and triangles" | `midsphere_touch` (with `face_counts`; `midsphere_cuts` for the 12 pentagons) |
| §1: the 90 corners of `O` on that sphere are exactly the 90 edge midpoints of the truncated icosahedron | `o_mid_real`, `ti_edges_real`, `ti_midsphere` |
| §1: no corner of `H` lies inside `O` and no corner of `O` inside `H` | `h_not_in_o`, `o_not_in_int_h`, `o_corners` (90 corners of `O` lie on faces of `H`, 12 outside it) |
| Table 1: `H` 80 corners, 102 faces (12 pentagons, 30 rhombi, 60 triangles); `O` 102 corners, 80 faces (20 hexagons, 60 kites); the compound 182 and 182 | the data sizes, `h_two`, `face_counts`, `polar_h`, `face_counts_o` |
| Table 1: core `H ∩ O` the rectified truncated icosahedron, 90 corners on the midsphere, 92 faces (12, 20, 60) | `core_real`, `rti_mid_real`, `rti_two`, `face_counts_rti` |
| Table 1: hull the joined truncated icosahedron (rhombic enneacontahedron), 92 corners, 90 rhombi (combinatorially; see jti_shapes: 30 rhombi and 60 kites), the core's polar | `hull_real`, `jti_two`, `face_counts_jti`, `polar_core` |
| §2: rTI and jtI are stations of the golden cycle `I ⊂ ID ⊂ O ⊂ rTI ⊂ TI ⊂ H ⊂ jtI ⊂ RT ⊂ I·φ³` | `o_subset_rti`, `rti_subset_ti`, `ti_subset_h`, `h_subset_jti`, `ico_subset_id`, `id_subset_o'`, `jti_subset_rt'`, `rt_subset_ip3`, `ip3_scaled` |
| Table 1: face shapes (H 12 pentagons, 30 rhombi, 60 triangles; O 20 regular hexagons, 60 kites; core 12 regular pentagons, 20 regular hexagons, 60 triangles) | `h_faces`, `h_shapes`, `o_faces`, `o_shapes`, `rti_faces`, `rti_shapes` |
| Table 1: hull "90 rhombi" | `jti_faces`, `jti_shapes`: **corrected**, 30 rhombi and 60 kites; 90 rhombi holds only for the combinatorial type |
| Table 1 caption: "volumes float" (no values listed) | `volume_h`, `volume_o`, `volume_core`, `volume_hull`, `volume_compound`: exact |

Not formalised, with the reason: the comparison with the classical truncated icosahedron–pentakis dodecahedron compound (§2) and the search
record (§3), which are descriptive. "No corner of `O` inside `H`" is proved in the form the data allow: 90 corners of `O`
lie on faces of `H` (so not in its interior) and 12 outside it. The edges of `TI` are given as its shortest corner pairs
(`ti_edges_real`). **Correction found:** Table 1 calls the hull's 90 faces rhombi; exactly, 60 of them are kites that are not
rhombi (`jti_shapes`). These limits are stated in `formalization.yaml` (`status`, `fidelity`) and in `CLAIMS.md`.

## Proof account

Each station of the golden cycle is given by exact corners and face planes in ℤ[φ] (scaled to integers), and is proved
to be both the solid of its planes and the hull of its corners from kernel-checked certificates (`DictoNesting/Hull.lean`,
`DictoNesting/HullFan.lean`, `DictoNesting/Cycle/St_*.lean`: every corner satisfies every plane, and a face-fan cover,
each face's corners in cyclic order with the face across each edge, the exact edge multiple, positive fan triangles and a
pair of opposite corners, puts every point of the planes' solid in the hull); the steps of the cycle follow from exact checks that every corner of one station
satisfies every face inequality of the next (`DictoNesting/Cycle/Steps.lean`). `Grp7/Rec009.lean` computes the poles
`qc` of `H`'s face planes in the midsphere, matches them with `(6 − 3φ)` times the cycle's Ogdoecontahedron, proves that
`O` is the solid of the planes `hP j · x ≤ r2` and the hull of `qc` (by covering its planes with those of a scaled
station), the core and hull, the edges of `TI` and the face kinds, all by exact decisions in ℤ[φ] (`decide +kernel`) and
`ev_pos` (exact positivity through the norm) as the bridge to the reals. `Grp7/Sphere.lean` holds the general lemmas
used on top, in real terms: the polar of a hull of corners is the solid of the corners' planes (`polarIn_cornerSolid`);
two plane lists cut the same solid when their planes match one to one up to positive factors (`faceSolid_eq_of_match`);
a plane with `b² = ρ |a|²` touches the sphere `|x|² = ρ` at its pole only and has the ball on one side (`tangent_plane`,
from `|x|² = |x − q|² + ρ` on the plane); a plane nearer the centre cuts the open ball (`plane_cuts`); a point on a
supporting plane is not interior (`not_mem_interior_of_plane`). `Grp7/Rec009b.lean` applies them: self-duality by
matching `qc i · x ≤ r2` with `hA i · x ≤ hB i`; the midsphere touch from the exact identities `hB i · qc i = r2 · hA i`
and `hB i² = r2 |hA i|²` for the 90 faces with three or four corners; the core's polar by matching the 90 corners of
`rTI` with the 90 face planes of `jtI`. `Grp7/Faces.lean` defines face lists, edges, sides and diagonals in general;
`Grp7/Rec009c.lean` checks the face lists and shapes of `H`, `O`, `rTI`, `jtI` and the rest of the golden cycle exactly.

The volumes reuse the face-fan cover certificates of the hull theorems. A convex solid containing the centre is the union
of the fan tetrahedra `0, vⱼ,₀, vⱼ,ₖ, vⱼ,ₖ₊₁` of its faces, which meet only in planes, so its volume is the sum of
`det(vⱼ,₀, vⱼ,ₖ, vⱼ,ₖ₊₁) / 6` (`DictoNesting/VolFan.lean`, `volume_polyP`; the tetrahedron `0, p, q, r` has volume
`|det| / 6`, `DictoNesting/VolTet.lean`, from the corner simplex of `DictoNesting/VolCorner.lean`, which Mathlib's volume
of the sum-norm ball gives by three halvings). `DictoNesting/VolCover.lean` adds to a cover certificate the two checks
the volume needs (each face's fan is convex; distinct faces have distinct planes) and evaluates the sum as one element of
ℤ[φ]. `Grp7/Rec009v.lean` runs these checks for `H`, the cycle's `O`, `rTI` and `jtI`, scales `O` by `(6 − 3φ)³`
(`o_scaled`), takes the compound as `H` plus `O` less the core (`core_real`) and divides by `228³`.

## Checks

* Full build (`lake build`) on a Linux machine; only the standard axioms `propext`, `Classical.choice`, `Quot.sound`
  for all 44 compared theorems (`#print axioms`).
* No `sorry`, `admit`, `native_decide` or `axiom` outside `Challenge.lean`.
* Controls: 58 altered statements, each rejected: 14 exact checks with one number changed (self-duality and the core's
  polar in a sphere one unit larger; the touch condition for the pentagons and at a sphere one unit larger; the 12 far
  corners on the midsphere; the edge length, corner radius and midpoint radius of `TI` one unit off; 21 hexagon planes,
  13 pentagon planes, five corners per plane of `jtI`; `H`'s fan total one unit off; `O`'s scale squared, not cubed; a
  non-convex fan order on `jtI`) and the 44 compared statements each altered (wrong solid, scale, count, shape, order,
  direction or volume) with their proof.
* `scripts/verify-comparator.sh`: the local comparator accepts `Solution.lean` against `Challenge.lean` with Lean's
  kernel, NanoDa and con-ron (`CON_RON_JOBS` limits con-ron's jobs on small machines).
* `Challenge.lean` and `Solution.lean` are generated by `scripts/mk_challenge.py`; `scripts/check-lean-sources.py`
  checks the module headers and line limits.

## Credits

The DICTO Hecatodihedron, the DICTO Ogdoecontahedron, their pairing and the name are DICTO's. Compounds of a solid with its polar, the rectified truncated icosahedron and the rhombic
enneacontahedron are known (MathWorld; Wikipedia; McCooey; G. W. Hart), as the paper states. Mathlib and the
Lean FRO toolchain.

## Building

```
lake exe cache get
lake build
scripts/verify-comparator.sh
```

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The entry is submitted through Palomar's form,
https://submit.palomar-registry.org/. The largest module (`DictoNesting/Cycle/St_h.lean`)
needs about 12 GB of memory and half an hour.

## Licence

Apache-2.0 (the Lean code). The paper is CC BY-SA 4.0.
