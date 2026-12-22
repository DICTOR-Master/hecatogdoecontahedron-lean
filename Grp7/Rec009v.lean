module

public import Grp7.Rec009b
public import DictoNesting.VolCover

@[expose] public section

/-!
# Record 009 (The DICTO Hecatogdoecontahedron, Table 1): the volumes, exact

Table 1's caption says the volumes are float. Here they are exact, in the paper's units (the frame's coordinates over
228), from the face-fan certificates of the hull theorems (`DictoNesting.VolCover`): the kernel checks that each face's
fan is convex and that distinct faces have distinct planes, and evaluates the sum `T` of the fan determinants in `ℤ[φ]`
(volume `T / 6` in the frame).

* `volume_h`: `H` has volume `(189√5 − 365)/4` ≈ 14.4042 (the value of paper #28 for the same solid);
* `volume_o`: `O`, at the compound's size (`(6 − 3φ)` times the golden cycle's `O`, `o_scaled`), `(1395√5 − 1125)/152`
  ≈ 13.1205;
* `volume_core`: the common core `rTI = H ∩ O`, `(73√5 − 60)/8` ≈ 12.9041;
* `volume_hull`: the hull `jtI`, `(1800√5 − 3465)/38` ≈ 14.7348;
* `volume_compound`: the compound `H ∪ O`, `(7190√5 − 13855)/152` ≈ 14.6206 (volume of `H` plus that of `O` less that
  of the core, `core_real`).

With Claude (Anthropic).
-/

namespace Grp7.Rec009v

open Set MeasureTheory DictoHeptahedraProof DictoNesting DictoNesting.VolCover Grp7.Rec009 Grp7.Rec009b
open scoped Pointwise

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `H`: convex fans, distinct planes. -/
theorem h_vol : ZVol hA hB hP hFanL where
  order := by decide +kernel
  distinct := by decide +kernel

theorem h_total : ∑ j, ∑ k ∈ Finset.Ico 1 ((hFanL j).length - 1),
    zvDet (HullFan.zfc hP hFanL j 0) (HullFan.zfc hP hFanL j k) (HullFan.zfc hP hFanL j (k + 1)) =
      (-9849304512, 6720283584) := by decide +kernel

/-- The golden cycle's `O`: convex fans, distinct planes. -/
theorem o_vol : ZVol oA oB oP oFanL where
  order := by decide +kernel
  distinct := by decide +kernel

theorem o_total : ∑ j, ∑ k ∈ Finset.Ico 1 ((oFanL j).length - 1),
    zvDet (HullFan.zfc oP oFanL j 0) (HullFan.zfc oP oFanL j k) (HullFan.zfc oP oFanL j (k + 1)) =
      (168428160, 279154080) := by decide +kernel

/-- `rTI`: convex fans, distinct planes. -/
theorem rti_vol : ZVol rtiA rtiB rtiP rtiFanL where
  order := by decide +kernel
  distinct := by decide +kernel

theorem rti_total : ∑ j, ∑ k ∈ Finset.Ico 1 ((rtiFanL j).length - 1),
    zvDet (HullFan.zfc rtiP rtiFanL j 0) (HullFan.zfc rtiP rtiFanL j k) (HullFan.zfc rtiP rtiFanL j (k + 1)) =
      (-1182272112, 1297832544) := by decide +kernel

/-- `jtI`: convex fans, distinct planes. -/
theorem jti_vol : ZVol jtiA jtiB jtiP jtiFanL where
  order := by decide +kernel
  distinct := by decide +kernel

theorem jti_total : ∑ j, ∑ k ∈ Finset.Ico 1 ((jtiFanL j).length - 1),
    zvDet (HullFan.zfc jtiP jtiFanL j 0) (HullFan.zfc jtiP jtiFanL j k) (HullFan.zfc jtiP jtiFanL j (k + 1)) =
      (-9853047360, 6737126400) := by decide +kernel

/-! Volumes in the frame (`T / 6`). -/

lemma vol_h : volume (cornerSolid hP) = ENNReal.ofReal (ev (-9849304512, 6720283584) / 6) := by
  rw [← h_two]; exact volume_faceSolid_eq h_cover h_two h_vol _ h_total

lemma vol_oP : volume (cornerSolid oP) = ENNReal.ofReal (ev (168428160, 279154080) / 6) := by
  rw [← o_two]; exact volume_faceSolid_eq o_cover o_two o_vol _ o_total

lemma vol_rti : volume (cornerSolid rtiP) = ENNReal.ofReal (ev (-1182272112, 1297832544) / 6) := by
  rw [← rti_two]; exact volume_faceSolid_eq rti_cover rti_two rti_vol _ rti_total

lemma vol_jti : volume (cornerSolid jtiP) = ENNReal.ofReal (ev (-9853047360, 6737126400) / 6) := by
  rw [← jti_two]; exact volume_faceSolid_eq jti_cover jti_two jti_vol _ jti_total

/-- `O` at the compound's size: `(6 − 3φ)³` times the volume of the cycle's `O`. -/
lemma vol_o : volume (cornerSolid qc) = ENNReal.ofReal (ev (-1178997120, 1305318240) / 6) := by
  have hc : 0 < ev (6, -3) := ev_pos (by decide)
  have hk : ev (-1178997120, 1305318240) = ev (6, -3) ^ 3 * ev (168428160, 279154080) := by
    have e : ((-1178997120, 1305318240) : ZP) = zpMul (zpMul (zpMul (6, -3) (6, -3)) (6, -3)) (168428160, 279154080) := by
      decide +kernel
    rw [e, ev_mul, ev_mul, ev_mul]; ring
  rw [o_scaled, Measure.addHaar_smul, Module.finrank_fin_fun, vol_oP, ← ENNReal.ofReal_mul (by positivity),
    abs_of_pos (pow_pos hc 3), hk, mul_div_assoc]

/-- The compound `H ∪ O`: the volumes of `H` and `O` less that of the core. -/
lemma vol_union : volume (cornerSolid hP ∪ cornerSolid qc) =
    ENNReal.ofReal (ev (-9846029520, 6727769280) / 6) := by
  have hm : NullMeasurableSet (cornerSolid qc) volume := (convex_convexHull ℝ _).nullMeasurableSet volume
  have e := measure_union_add_inter₀ (μ := volume) (cornerSolid hP) hm
  rw [core_real, vol_h, vol_o, vol_rti] at e
  have hh : 0 ≤ ev (-9849304512, 6720283584) / 6 := div_nonneg (ev_nonneg (by decide +kernel)) (by norm_num)
  have ho : 0 ≤ ev (-1178997120, 1305318240) / 6 := div_nonneg (ev_nonneg (by decide +kernel)) (by norm_num)
  have hr : 0 ≤ ev (-1182272112, 1297832544) / 6 := div_nonneg (ev_nonneg (by decide +kernel)) (by norm_num)
  have hu : 0 ≤ ev (-9846029520, 6727769280) / 6 := div_nonneg (ev_nonneg (by decide +kernel)) (by norm_num)
  have hs : ev (-9849304512, 6720283584) / 6 + ev (-1178997120, 1305318240) / 6 =
      ev (-9846029520, 6727769280) / 6 + ev (-1182272112, 1297832544) / 6 := by simp only [ev]; push_cast; ring
  rw [← ENNReal.ofReal_add hh ho, hs, ENNReal.ofReal_add hu hr] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

/-- From the frame to the paper's units (coordinates over 228). -/
lemma vol_paper {S : Set (Fin 3 → ℝ)} {T : ZP} (h : volume S = ENNReal.ofReal (ev T / 6)) :
    volume ((1 / 228 : ℝ) • S) = ENNReal.ofReal (ev T / 6 / 228 ^ 3) := by
  rw [Measure.addHaar_smul, Module.finrank_fin_fun, h, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_pos (by norm_num)]; ring

/-- **The volume of `H`** in the paper's units: `(189√5 − 365)/4` ≈ 14.4042. -/
theorem volume_h : MeasureTheory.volume ((1 / 228 : ℝ) • cornerSolid hP) =
    ENNReal.ofReal ((189 * Real.sqrt 5 - 365) / 4) := by
  rw [vol_paper vol_h]; congr 1; simp only [ev, gold]; push_cast; ring

/-- **The volume of `O`** (at the compound's size) in the paper's units: `(1395√5 − 1125)/152` ≈ 13.1205. -/
theorem volume_o : MeasureTheory.volume ((1 / 228 : ℝ) • cornerSolid qc) =
    ENNReal.ofReal ((1395 * Real.sqrt 5 - 1125) / 152) := by
  rw [vol_paper vol_o]; congr 1; simp only [ev, gold]; push_cast; ring

/-- **The volume of the common core `rTI`** in the paper's units: `(73√5 − 60)/8` ≈ 12.9041. -/
theorem volume_core : MeasureTheory.volume ((1 / 228 : ℝ) • cornerSolid rtiP) =
    ENNReal.ofReal ((73 * Real.sqrt 5 - 60) / 8) := by
  rw [vol_paper vol_rti]; congr 1; simp only [ev, gold]; push_cast; ring

/-- **The volume of the hull `jtI`** in the paper's units: `(1800√5 − 3465)/38` ≈ 14.7348. -/
theorem volume_hull : MeasureTheory.volume ((1 / 228 : ℝ) • cornerSolid jtiP) =
    ENNReal.ofReal ((1800 * Real.sqrt 5 - 3465) / 38) := by
  rw [vol_paper vol_jti]; congr 1; simp only [ev, gold]; push_cast; ring

/-- **The volume of the compound `H ∪ O`** in the paper's units: `(7190√5 − 13855)/152` ≈ 14.6206. -/
theorem volume_compound : MeasureTheory.volume ((1 / 228 : ℝ) • (cornerSolid hP ∪ cornerSolid qc)) =
    ENNReal.ofReal ((7190 * Real.sqrt 5 - 13855) / 152) := by
  rw [vol_paper vol_union]; congr 1; simp only [ev, gold]; push_cast; ring

end Grp7.Rec009v
