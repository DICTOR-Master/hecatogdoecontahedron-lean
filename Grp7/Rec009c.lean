module

public import Grp7.Rec009
public import Grp7.Faces

@[expose] public section

/-!
# Record 009 (The DICTO Hecatogdoecontahedron, Table 1): the shapes of the faces

For `H`, `O`, the common core `rTI` and the hull `jtI`, each face plane's corners are listed in cyclic order (`hF`, `oF`,
`rtiF`, `jtiF`): the list has no repeats, holds exactly the corners on the plane, and each two consecutive corners lie on two
common face planes (an edge), so the list runs round the face's boundary. Then, exactly: `H` has 12 regular pentagons
(equal sides, equal diagonals), 30 rhombi and 60 isosceles triangles; `O` has 20 regular hexagons (equal sides, equal short
diagonals) and 60 kites (two pairs of equal adjacent sides, not rhombi); `rTI` has 12 regular pentagons, 20 regular
hexagons and 60 isosceles triangles; `jtI` has 30 rhombi and **60 kites that are not rhombi** (Table 1's "90 rhombi" holds
only for the faces' combinatorics, as in the rhombic enneacontahedron).

With Claude (Anthropic).
-/

namespace Grp7.Rec009c

open DictoHeptahedraProof DictoNesting Grp7.Rec009 Grp7.Faces

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def hF : Fin 102 → List (Fin 80) := ![[18, 11, 71], [3, 2, 18], [19, 2, 4], [28, 14, 36], [16, 7, 32], [42, 16, 28], [70, 10, 19], [57, 41, 79], [66, 6, 59], [74, 59, 76], [39, 0, 23], [49, 23, 73], [34, 32, 75], [34, 9, 14], [45, 4, 47], [71, 25, 53], [75, 58, 74], [63, 37, 51], [63, 47, 72], [36, 27, 49], [21, 12, 72], [73, 46, 62], [51, 43, 65], [70, 45, 65], [79, 40, 56], [57, 7, 31], [53, 31, 42], [79, 66, 67], [58, 7, 67], [76, 33, 35], [37, 15, 29], [15, 8, 35], [61, 8, 68], [22, 0, 38], [72, 22, 48], [78, 39, 55], [27, 9, 55], [30, 6, 56], [43, 30, 52], [52, 24, 70], [29, 17, 43], [33, 6, 17], [69, 68, 78], [48, 26, 37], [21, 4, 5], [5, 3, 20], [13, 0, 12], [73, 13, 20], [46, 3, 44], [64, 44, 71], [50, 36, 62], [64, 42, 50], [25, 1, 41], [10, 1, 11], [40, 1, 24], [69, 9, 60], [54, 38, 78], [54, 8, 26], [76, 61, 77], [77, 60, 75], [11, 18, 2, 19, 10], [37, 29, 43, 51], [72, 47, 4, 21], [32, 34, 14, 28, 16], [19, 4, 45, 70], [56, 6, 66, 79], [75, 32, 7, 58], [76, 35, 8, 61], [14, 9, 27, 36], [72, 12, 0, 22], [62, 36, 49, 73], [51, 65, 45, 47, 63], [65, 43, 52, 70], [42, 31, 7, 16], [31, 53, 25, 41, 57], [59, 74, 58, 67, 66], [79, 67, 7, 57], [59, 6, 33, 76], [38, 0, 39, 78], [72, 48, 37, 63], [55, 39, 23, 49, 27], [20, 3, 46, 73], [71, 53, 42, 64], [56, 40, 24, 52, 30], [17, 6, 30, 43], [17, 29, 15, 35, 33], [55, 9, 69, 78], [37, 26, 8, 15], [4, 2, 3, 5], [23, 0, 13, 73], [12, 21, 5, 20, 13], [71, 44, 3, 18], [42, 28, 36, 50], [62, 46, 44, 64, 50], [71, 11, 1, 25], [41, 1, 40, 79], [24, 1, 10, 70], [60, 9, 34, 75], [78, 68, 8, 54], [26, 48, 22, 38, 54], [75, 74, 76, 77], [68, 69, 60, 77, 61]]
def oF : Fin 80 → List (Fin 102) := ![[69, 46, 89, 10, 78, 33], [54, 95, 52, 94, 53, 96], [2, 60, 1, 88], [45, 88, 1, 91, 48, 81], [62, 14, 64, 2, 88, 44], [45, 90, 44, 88], [41, 77, 8, 65, 37, 84], [76, 28, 66, 4, 73, 25], [98, 32, 67, 31, 87, 57], [36, 68, 13, 97, 55, 86], [53, 60, 6, 96], [94, 0, 60, 53], [69, 20, 90, 46], [89, 46, 90, 47], [68, 3, 63, 13], [31, 85, 30, 87], [73, 4, 63, 5], [84, 40, 85, 41], [1, 60, 0, 91], [6, 60, 2, 64], [47, 90, 45, 81], [44, 90, 20, 62], [69, 33, 99, 34], [11, 80, 10, 89], [96, 39, 83, 54], [52, 74, 15, 94], [87, 43, 99, 57], [36, 80, 19, 68], [5, 63, 3, 92], [61, 30, 85, 40], [84, 37, 83, 38], [26, 74, 25, 73], [12, 63, 4, 66], [41, 85, 29, 77], [13, 63, 12, 97], [67, 29, 85, 31], [50, 92, 3, 68, 19, 70], [30, 61, 17, 79, 43, 87], [56, 99, 33, 78], [78, 10, 80, 35], [54, 83, 24, 95], [95, 7, 74, 52], [82, 26, 73, 5, 92, 51], [84, 38, 72, 22, 61, 40], [49, 93, 48, 91], [64, 14, 71, 23], [48, 93, 21, 81], [18, 71, 14, 62], [79, 34, 99, 43], [19, 80, 11, 70], [92, 50, 93, 51], [22, 71, 17, 61], [72, 38, 83, 39], [82, 15, 74, 26], [57, 99, 56, 98], [86, 35, 80, 36], [65, 24, 83, 37], [25, 74, 7, 76], [28, 75, 16, 66], [9, 75, 8, 77], [59, 101, 55, 97], [67, 32, 101, 58], [70, 21, 93, 50], [79, 17, 71, 18], [51, 93, 49, 82], [23, 71, 22, 72], [65, 8, 75, 27], [76, 27, 75, 28], [42, 101, 32, 98], [55, 101, 42, 86], [72, 39, 96, 6, 64, 23], [49, 91, 0, 94, 15, 82], [34, 79, 18, 62, 20, 69], [81, 21, 70, 11, 89, 47], [16, 75, 9, 100], [59, 97, 12, 66, 16, 100], [58, 100, 9, 77, 29, 67], [100, 58, 101, 59], [56, 78, 35, 86, 42, 98], [65, 27, 76, 7, 95, 24]]
def rtiF : Fin 92 → List (Fin 90) := ![[23, 15, 17], [19, 17, 44], [12, 6, 9], [4, 0, 3], [9, 3, 35], [30, 12, 38], [43, 38, 67], [43, 15, 50], [45, 18, 20], [18, 16, 24], [88, 87, 89], [84, 76, 81], [81, 55, 87], [55, 23, 27], [22, 20, 26], [70, 64, 68], [68, 37, 42], [62, 36, 64], [36, 4, 10], [71, 44, 69], [67, 63, 69], [63, 35, 61], [41, 30, 58], [58, 50, 76], [1, 0, 2], [46, 22, 51], [49, 16, 42], [82, 75, 84], [88, 56, 82], [25, 19, 21], [27, 25, 53], [52, 21, 47], [73, 40, 47], [78, 52, 60], [60, 32, 48], [28, 24, 56], [54, 26, 28], [89, 85, 86], [10, 6, 11], [37, 11, 29], [61, 33, 65], [71, 65, 73], [66, 34, 62], [59, 51, 77], [8, 2, 34], [48, 31, 59], [40, 14, 32], [57, 29, 41], [75, 49, 57], [85, 53, 79], [79, 78, 83], [83, 77, 80], [80, 54, 86], [46, 39, 74], [13, 5, 8], [31, 13, 39], [33, 1, 7], [7, 5, 14], [70, 45, 72], [74, 66, 72], [10, 4, 3, 9, 6], [44, 17, 15, 43, 67, 69], [81, 76, 50, 15, 23, 55], [87, 55, 27, 53, 85, 89], [70, 68, 42, 16, 18, 45], [67, 38, 12, 9, 35, 63], [50, 58, 30, 38, 43], [35, 3, 0, 1, 33, 61], [34, 2, 0, 4, 36, 62], [56, 24, 16, 49, 75, 82], [82, 84, 81, 87, 88], [27, 23, 17, 19, 25], [47, 21, 19, 44, 71, 73], [47, 40, 32, 60, 52], [26, 20, 18, 24, 28], [86, 54, 28, 56, 88, 89], [29, 11, 6, 12, 30, 41], [64, 36, 10, 11, 37, 68], [69, 63, 61, 65, 71], [78, 60, 48, 59, 77, 83], [51, 59, 31, 39, 46], [75, 57, 41, 58, 76, 84], [42, 37, 29, 57, 49], [53, 25, 21, 52, 78, 79], [80, 77, 51, 22, 26, 54], [86, 85, 79, 83, 80], [74, 39, 13, 8, 34, 66], [32, 14, 5, 13, 31, 48], [5, 7, 1, 2, 8], [65, 33, 7, 14, 40, 73], [72, 66, 62, 64, 70], [74, 72, 45, 20, 22, 46]]
def jtiF : Fin 90 → List (Fin 92) := ![[75, 71, 55, 84], [23, 4, 53, 82], [53, 4, 55, 71], [82, 53, 71, 77], [59, 51, 77, 71], [83, 11, 1, 29], [77, 51, 60, 82], [34, 6, 64, 46], [51, 34, 46, 60], [17, 6, 34, 51], [81, 9, 68, 73], [33, 21, 17, 51], [37, 6, 17, 21], [14, 9, 31, 40], [22, 18, 11, 83], [3, 2, 18, 22], [23, 18, 2, 4], [89, 73, 68, 87], [87, 86, 88, 89], [32, 20, 14, 40], [20, 16, 7, 36], [50, 16, 20, 32], [60, 46, 28, 82], [48, 1, 28, 46], [63, 9, 81, 90], [84, 26, 44, 56], [88, 69, 73, 89], [88, 39, 8, 69], [37, 21, 39, 88], [78, 6, 67, 72], [67, 6, 37, 88], [86, 72, 67, 88], [45, 43, 0, 27], [57, 45, 27, 85], [90, 43, 45, 63], [40, 31, 45, 57], [31, 9, 63, 45], [84, 12, 0, 26], [27, 0, 13, 85], [13, 0, 12, 19], [84, 55, 4, 25], [25, 19, 12, 84], [4, 2, 3, 5], [19, 25, 4, 5], [85, 13, 19, 24], [5, 3, 24, 19], [74, 40, 57, 85], [83, 61, 50, 76], [50, 32, 40, 58], [58, 40, 74, 70], [70, 76, 50, 58], [83, 52, 3, 22], [76, 70, 52, 83], [24, 3, 54, 85], [85, 54, 70, 74], [54, 3, 52, 70], [28, 1, 10, 82], [82, 10, 18, 23], [10, 1, 11, 18], [72, 66, 7, 79], [87, 36, 7, 66], [87, 66, 72, 86], [68, 9, 38, 87], [38, 9, 14, 20], [38, 20, 36, 87], [50, 35, 7, 16], [78, 72, 79, 91], [64, 6, 78, 91], [91, 79, 7, 65], [91, 48, 46, 64], [49, 1, 48, 91], [26, 0, 42, 44], [42, 0, 43, 90], [62, 44, 42, 90], [73, 69, 8, 80], [81, 73, 80, 90], [90, 80, 8, 62], [71, 75, 41, 59], [41, 33, 51, 59], [84, 56, 41, 75], [65, 47, 49, 91], [83, 29, 47, 61], [47, 29, 1, 49], [61, 47, 35, 50], [47, 65, 7, 35], [21, 15, 8, 39], [41, 15, 21, 33], [44, 62, 8, 30], [41, 30, 8, 15], [56, 44, 30, 41]]

/-- The planes `hP j · x ≤ r2` of `O`. -/
def oB (_ : Fin 80) : ZP := r2

/-- `hF` lists the corners of each face of `H` round its boundary. -/
theorem h_faces : ∀ i, (hF i).Nodup ∧ (∀ j ∈ hF i, zvDot (hA i) (hP j) = hB i) ∧ (hF i).length = onCount hA hB hP i ∧
    ∀ k < (hF i).length, isEdge hA hB hP (cyc (hF i) k).1 (cyc (hF i) k).2 = true := by
  decide +kernel

/-- **`H`: regular pentagons, rhombi, isosceles triangles.** -/
theorem h_shapes : ∀ i,
    ((hF i).length = 5 ∧ ∀ k < 5, sideF hP (hF i) k = sideF hP (hF i) 0 ∧ diagF hP (hF i) k = diagF hP (hF i) 0) ∨
    ((hF i).length = 4 ∧ ∀ k < 4, sideF hP (hF i) k = sideF hP (hF i) 0) ∨
    ((hF i).length = 3 ∧ (sideF hP (hF i) 0 = sideF hP (hF i) 1 ∨ sideF hP (hF i) 1 = sideF hP (hF i) 2 ∨
      sideF hP (hF i) 2 = sideF hP (hF i) 0)) := by
  decide +kernel

/-- `oF` lists the corners of each face of `O` round its boundary. -/
theorem o_faces : ∀ i, (oF i).Nodup ∧ (∀ j ∈ oF i, zvDot (hP i) (qc j) = oB i) ∧ (oF i).length = onCount hP oB qc i ∧
    ∀ k < (oF i).length, isEdge hP oB qc (cyc (oF i) k).1 (cyc (oF i) k).2 = true := by
  decide +kernel

/-- **`O`: regular hexagons and kites** (two pairs of equal adjacent sides, the pairs unequal). -/
theorem o_shapes : ∀ i,
    ((oF i).length = 6 ∧ ∀ k < 6, sideF qc (oF i) k = sideF qc (oF i) 0 ∧ diagF qc (oF i) k = diagF qc (oF i) 0) ∨
    ((oF i).length = 4 ∧
      ((sideF qc (oF i) 0 = sideF qc (oF i) 1 ∧ sideF qc (oF i) 2 = sideF qc (oF i) 3 ∧ sideF qc (oF i) 0 ≠ sideF qc (oF i) 2) ∨
       (sideF qc (oF i) 1 = sideF qc (oF i) 2 ∧ sideF qc (oF i) 3 = sideF qc (oF i) 0 ∧ sideF qc (oF i) 1 ≠ sideF qc (oF i) 3))) := by
  decide +kernel

/-- `rtiF` lists the corners of each face of `rTI` round its boundary. -/
theorem rti_faces : ∀ i, (rtiF i).Nodup ∧ (∀ j ∈ rtiF i, zvDot (rtiA i) (rtiP j) = rtiB i) ∧
    (rtiF i).length = onCount rtiA rtiB rtiP i ∧
    ∀ k < (rtiF i).length, isEdge rtiA rtiB rtiP (cyc (rtiF i) k).1 (cyc (rtiF i) k).2 = true := by
  decide +kernel

/-- **`rTI`: regular pentagons, regular hexagons, isosceles triangles.** -/
theorem rti_shapes : ∀ i,
    ((rtiF i).length = 5 ∧ ∀ k < 5, sideF rtiP (rtiF i) k = sideF rtiP (rtiF i) 0 ∧
      diagF rtiP (rtiF i) k = diagF rtiP (rtiF i) 0) ∨
    ((rtiF i).length = 6 ∧ ∀ k < 6, sideF rtiP (rtiF i) k = sideF rtiP (rtiF i) 0 ∧
      diagF rtiP (rtiF i) k = diagF rtiP (rtiF i) 0) ∨
    ((rtiF i).length = 3 ∧ (sideF rtiP (rtiF i) 0 = sideF rtiP (rtiF i) 1 ∨ sideF rtiP (rtiF i) 1 = sideF rtiP (rtiF i) 2 ∨
      sideF rtiP (rtiF i) 2 = sideF rtiP (rtiF i) 0)) := by
  decide +kernel

/-- `jtiF` lists the corners of each face of `jtI` round its boundary. -/
theorem jti_faces : ∀ i, (jtiF i).Nodup ∧ (∀ j ∈ jtiF i, zvDot (jtiA i) (jtiP j) = jtiB i) ∧
    (jtiF i).length = onCount jtiA jtiB jtiP i ∧
    ∀ k < (jtiF i).length, isEdge jtiA jtiB jtiP (cyc (jtiF i) k).1 (cyc (jtiF i) k).2 = true := by
  decide +kernel

/-- **`jtI`: 30 rhombi and 60 kites that are not rhombi.** -/
theorem jti_shapes : (∀ i, (jtiF i).length = 4 ∧
    ((∀ k < 4, sideF jtiP (jtiF i) k = sideF jtiP (jtiF i) 0) ∨
     (sideF jtiP (jtiF i) 0 = sideF jtiP (jtiF i) 1 ∧ sideF jtiP (jtiF i) 2 = sideF jtiP (jtiF i) 3 ∧
        sideF jtiP (jtiF i) 0 ≠ sideF jtiP (jtiF i) 2) ∨
     (sideF jtiP (jtiF i) 1 = sideF jtiP (jtiF i) 2 ∧ sideF jtiP (jtiF i) 3 = sideF jtiP (jtiF i) 0 ∧
        sideF jtiP (jtiF i) 1 ≠ sideF jtiP (jtiF i) 3))) ∧
    ((List.finRange 90).filter fun i => (List.range 4).all fun k =>
      decide (sideF jtiP (jtiF i) k = sideF jtiP (jtiF i) 0)).length = 30 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

end Grp7.Rec009c

namespace Grp7.Rec009c

open DictoHeptahedraProof DictoNesting

/-- **The golden cycle `I ⊂ ID ⊂ O ⊂ rTI ⊂ TI ⊂ H ⊂ jtI ⊂ RT ⊂ I·φ³`** (Section 2), the steps not stated above. -/
theorem ico_subset_id : cornerSolid icoP ⊆ cornerSolid idP := ico_subset_dp.trans dp_subset_id
theorem id_subset_o' : cornerSolid idP ⊆ cornerSolid oP := id_subset_o
theorem jti_subset_rt' : cornerSolid jtiP ⊆ cornerSolid rtP := jti_subset_rt
theorem rt_subset_ip3 : cornerSolid rtP ⊆ cornerSolid ip3P := rt_subset_m.trans m_subset_ip3

/-- The last station is the first one `φ³ = 1 + 2φ` times larger. -/
theorem ip3_scaled : (∀ j, ∃ k, ip3P j = zvSmul (1, 2) (icoP k)) ∧ ∀ k, ∃ j, ip3P j = zvSmul (1, 2) (icoP k) := by
  constructor <;> decide +kernel

end Grp7.Rec009c
