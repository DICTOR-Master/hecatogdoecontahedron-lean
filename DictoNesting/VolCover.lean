module

public import DictoNesting.VolFan
public import DictoNesting.HullFan

@[expose] public section

/-!
# Exact volumes from the face-fan cover certificates

A solid `faceSolid A B` with exact `ℤ[φ]` data whose hull theorem was proved from a face-fan cover certificate
(`HullFan.ZCover`: the corners of each face in cyclic order, each edge between two faces, positive fan triangles) needs only
two more exact checks for its volume (`ZVol`): each face's fan is convex (`det(v₀, vᵢ, vₗ) ≥ 0` for `i < l`) and distinct
faces have distinct planes. With the hull theorem `faceSolid A B = cornerSolid P` (so every corner lies in every face
half-space) these give the fan certificate of `DictoNesting.VolFan`, so the volume is the sum of the fan determinants over six (`volume_faceSolid_eq`);
the sum is one element `T` of `ℤ[φ]`, evaluated by the kernel. This is the method of `DictoNesting.VolZ` (roadmap L3.3),
restated on the cover certificate and on `Fin 3 → ℝ`.

With Claude (Anthropic).
-/

namespace DictoNesting.VolCover

open MeasureTheory Set DictoHeptahedraProof DictoNesting

lemma dot3_evV (u w : ZV) : dot3 (evV u) (evV w) = ev (zvDot u w) := by
  rw [← fLin_evV]; simp [dot3, fLin, evV]

lemma cross3_evV (u w : ZV) : cross3 (evV u) (evV w) = evV (zvCross u w) := by
  funext i; fin_cases i <;> simp [cross3, evV, zvCross, ev_sub, ev_mul]

lemma trip_evV (u w z : ZV) : trip (evV u) (evV w) (evV z) = ev (zvDet u w z) := by
  rw [trip_eq_dot', cross3_evV, dot3_evV, zvDet]

lemma ev_zpNeg (x : ZP) : ev (zpNeg x) = -ev x := by simp [ev, zpNeg]; ring

lemma ev_add' (x y : ZP) : ev (x + y) = ev x + ev y := by simp [ev]; ring

/-- `ev` as an additive map. -/
noncomputable def evHom : ZP →+ ℝ where
  toFun := ev
  map_zero' := by simp [ev]
  map_add' := ev_add'

/-- A nonzero test for a `ℤ[φ]` vector: some coordinate has a sign. -/
def zvNZ (w : ZV) : Bool :=
  zpPos w.1 || zpPos (zpNeg w.1) || zpPos w.2.1 || zpPos (zpNeg w.2.1) || zpPos w.2.2 || zpPos (zpNeg w.2.2)

lemma evV_ne_zero {w : ZV} (h : zvNZ w = true) : evV w ≠ 0 := by
  intro h0
  have e0 := congrFun h0 0; have e1 := congrFun h0 1; have e2 := congrFun h0 2
  simp only [evV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] at e0 e1 e2
  simp only [zvNZ, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · have := ev_pos h; linarith
  · have := ev_pos h; rw [ev_zpNeg] at this; linarith
  · have := ev_pos h; linarith
  · have := ev_pos h; rw [ev_zpNeg] at this; linarith
  · have := ev_pos h; linarith
  · have := ev_pos h; rw [ev_zpNeg] at this; linarith

/-- The two checks a cover certificate needs for the volume: convex fans and distinct face planes. -/
structure ZVol {nF nP : ℕ} (A : Fin nF → ZV) (B : Fin nF → ZP) (P : Fin nP → ZV) (L : Fin nF → List (Fin nP)) :
    Prop where
  order : ∀ j, ∀ l < (L j).length, ∀ i < l, 1 ≤ i →
    zpNonneg (zvDet (HullFan.zfc P L j 0) (HullFan.zfc P L j i) (HullFan.zfc P L j l)) = true
  distinct : ∀ j j', j ≠ j' → zvNZ (zvSub (zvSmul (B j') (A j)) (zvSmul (B j) (A j'))) = true

variable {nF nP : ℕ} {A : Fin nF → ZV} {B : Fin nF → ZP} {P : Fin nP → ZV} {L : Fin nF → List (Fin nP)}
  {g : Fin nF → ℕ → Fin nF} {μn : Fin nF → ℕ → ZP} {μd : ℕ}

lemma fanCert_of_cover (h : HullFan.ZCover A B P L g μn μd) (hfc : faceSolid A B = cornerSolid P) (h' : ZVol A B P L) :
    FanCert (fun j => evV (A j)) (fun j => ev (B j)) (fun j => (L j).length)
      (fun j k => evV (HullFan.zfc P L j k)) where
  nF_pos := h.nF_pos
  b_pos j := ev_pos (h.b_pos j)
  m_ge := h.m_ge
  cyc j := by simp [HullFan.zfc]
  on_face j k hk := by rw [dot3_evV, h.on_face j k hk]
  in_poly j k _ i := by
    obtain ⟨q, hq⟩ := HullFan.zfc_mem P L j k (by have := h.m_ge j; omega)
    have hm : evV (P q) ∈ faceSolid A B := hfc ▸ subset_convexHull ℝ _ ⟨q, rfl⟩
    rw [hq]
    have e : dot3 (evV (A i)) (evV (P q)) = fLin (A i) (evV (P q)) := by simp [fLin, dot3, evV]
    rw [e]; exact hm i
  edge j k hk := by
    obtain ⟨hμ, he⟩ := h.edge j k hk
    refine ⟨g j k, ev (μn j k) / μd, div_pos (ev_pos hμ) (by exact_mod_cast h.μd_pos), ?_⟩
    have e := congrArg evV he
    rw [evV_smul, evV_smul, evV_sub, evV_smul, evV_smul, ← cross3_evV] at e
    have hd : ev ((μd : ℤ), 0) = (μd : ℝ) := by simp [ev]
    rw [hd] at e
    have hμd : (μd : ℝ) ≠ 0 := by exact_mod_cast h.μd_pos.ne'
    funext i
    have := congrFun e i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
    field_simp
    linarith
  tri_pos j k hk1 hk2 := by rw [trip_evV]; exact ev_pos (h.tri_pos j k (by omega) hk1 hk2)
  order j i l hi hil hl := by rw [trip_evV]; exact ev_nonneg (h'.order j l hl i hil hi)
  distinct j j' hne := by
    have := evV_ne_zero (h'.distinct j j' hne)
    rwa [evV_sub, evV_smul, evV_smul] at this

lemma faceSolid_eq_polyP (A : Fin nF → ZV) (B : Fin nF → ZP) :
    faceSolid A B = polyP (fun j => evV (A j)) (fun j => ev (B j)) := by
  ext x
  simp only [faceSolid, polyP, Set.mem_ofPred_eq]
  refine forall_congr' fun j => ?_
  have e : fLin (A j) x = dot3 (evV (A j)) x := by simp [fLin, dot3, evV]
  rw [e]

/-- **The volume of a `ℤ[φ]` solid from its cover certificate**, its hull theorem and `ZVol`: the sum `T` of the fan
determinants over six. -/
theorem volume_faceSolid_eq (h : HullFan.ZCover A B P L g μn μd) (hfc : faceSolid A B = cornerSolid P)
    (h' : ZVol A B P L)
    (T : ZP) (hT : ∑ j, ∑ k ∈ Finset.Ico 1 ((L j).length - 1),
      zvDet (HullFan.zfc P L j 0) (HullFan.zfc P L j k) (HullFan.zfc P L j (k + 1)) = T) :
    volume (faceSolid A B) = ENNReal.ofReal (ev T / 6) := by
  have hc := fanCert_of_cover h hfc h'
  rw [faceSolid_eq_polyP, volume_polyP hc]
  have hpos : ∀ j, ∀ k ∈ Finset.Ico 1 ((L j).length - 1),
      0 ≤ trip (evV (HullFan.zfc P L j 0)) (evV (HullFan.zfc P L j k)) (evV (HullFan.zfc P L j (k + 1))) / 6 := by
    intro j k hk; rw [Finset.mem_Ico] at hk
    exact div_nonneg (hc.tri_pos j k hk.1 (by omega)).le (by norm_num)
  rw [Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_sum_of_nonneg (hpos j)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg (hpos j)]
  congr 1
  have : ev T = evHom T := rfl
  rw [this, ← hT, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trip_evV]; rfl

end DictoNesting.VolCover
