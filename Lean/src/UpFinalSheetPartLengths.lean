import UpFinalSheetPartVol
import UpFinalSheetPartWidths
import UpFinalSheetPartFiber

set_option autoImplicit false

namespace Erdos137.FinalSheetAssembly

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlan
open Erdos137.FinalStage Erdos137.FinalClose Erdos137.FinalSheetHelpers
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative

open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- Exact single-row length sum over `RowOldFiberTag`. -/
theorem rowOldFiberSlot_len_sum
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    {i₀ : Fin (G * (m₁ + fillerCount A B.a_yg))}
    (x_old : {j : Fin (G * (m₁ + fillerCount A B.a_yg)) // i₀ < j} → ℝ)
    (r : Fin G) (z_eff : Fin m₁)
    (h_fill : ∀ idx : Fin (fillerCount A B.a_yg),
      i₀ < filler G m₁ (fillerCount A B.a_yg) (r, idx))
    (s : Fin (Fintype.card J_sym + 1)) (inc : Bool)
    (h_cand : inc = true → i₀ < candidate G m₁ (fillerCount A B.a_yg) (r, z_eff))
    (y : Parts X Z) :
    (∑ tag : RowOldFiberTag B s inc y,
      (Past.old A.m i₀ x_old (gridSlotWidth B) (gridSlotWidth_pos B)
        (rowOldFiberSlot B r z_eff h_fill s inc h_cand y tag)).len) =
      ∑ g' : Gal(E/ℚ),
        ((ordinary B.p (Fin.last (Fintype.card J_sym)) -
          symVol A y g' (Fin.last (Fintype.card J_sym))) +
          if inc then symVol A y g' s else 0) := by
  have halloc_w : ∀ (g' : Gal(E/ℚ)) (j : Fin (Fintype.card J_sym)),
      (Module.finrank ℚ E : ℝ) * (∑ i : Fin ((B.a_yg y g').n j), (B.a_yg y g').w j i) =
        PrimeSplit.increment (ordinary B.p) (symVol A y g') j := by
    intro g' j
    have hrun : ∀ s' : Fin (Fintype.card J_sym + 1),
        (∑ x : RunIndex (B.a_yg y g').n (Module.finrank ℚ E) s', (B.a_yg y g').width s' x) =
          ∑ q : Fin s'.val, (Module.finrank ℚ E : ℝ) *
            ∑ i : Fin ((B.a_yg y g').n (PrimeSplit.earlier s' q)),
              (B.a_yg y g').w (PrimeSplit.earlier s' q) i := by
      intro s'
      unfold RunIndex Allocation.width
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (Finset.mul_sum univ
        (fun i => (B.a_yg y g').w (PrimeSplit.earlier s' q) i) (Module.finrank ℚ E : ℝ)).symm
    have hsucc := (B.a_yg y g').fit j.succ Module.finrank_pos (symVol_zero A y g')
    have hcast := (B.a_yg y g').fit j.castSucc Module.finrank_pos (symVol_zero A y g')
    rw [hrun j.succ] at hsucc
    rw [hrun j.castSucc] at hcast
    have hsplit :
        (∑ q : Fin j.succ.val, (Module.finrank ℚ E : ℝ) *
            ∑ i : Fin ((B.a_yg y g').n (PrimeSplit.earlier j.succ q)),
              (B.a_yg y g').w (PrimeSplit.earlier j.succ q) i) =
          (∑ q : Fin j.castSucc.val, (Module.finrank ℚ E : ℝ) *
            ∑ i : Fin ((B.a_yg y g').n (PrimeSplit.earlier j.castSucc q)),
              (B.a_yg y g').w (PrimeSplit.earlier j.castSucc q) i) +
          (Module.finrank ℚ E : ℝ) * ∑ i : Fin ((B.a_yg y g').n j), (B.a_yg y g').w j i := by
      change (∑ q : Fin (j.val + 1), _) = (∑ q : Fin j.val, _) + _
      rw [Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_) ?_
      · have heq : PrimeSplit.earlier j.succ q.castSucc = PrimeSplit.earlier j.castSucc q :=
          Fin.ext rfl
        rw [heq]
      · have heq : PrimeSplit.earlier j.succ (Fin.last j.val) = j :=
          Fin.ext (by simp [PrimeSplit.earlier])
        rw [heq]
    unfold PrimeSplit.increment
    linarith only [hsucc, hcast, hsplit]
  have htel : ∀ {N_t : ℕ} (f : Fin (N_t + 1) → ℝ) (s' : Fin (N_t + 1)),
      (∑ j : Fin N_t, if s'.val ≤ j.val then f j.succ - f j.castSucc else 0) =
        f (Fin.last N_t) - f s' := by
    intro N_t
    induction N_t with
    | zero =>
      intro f s'
      have hs0 : s' = 0 := Fin.ext (by omega)
      subst hs0; simp
    | succ N_t ih =>
      intro f s'
      rw [Fin.sum_univ_castSucc]
      by_cases hsl : s'.val = N_t + 1
      · have hs : s' = Fin.last (N_t + 1) := Fin.ext (by simpa using hsl)
        subst hs
        have h1 : ∀ j : Fin N_t, ¬ (Fin.last (N_t + 1)).val ≤ j.castSucc.val := fun j => by
          simp only [Fin.val_last, Fin.val_castSucc]; omega
        have h2 : ¬ (Fin.last (N_t + 1)).val ≤ (Fin.last N_t).val := by
          simp only [Fin.val_last]; omega
        rw [Finset.sum_eq_zero fun j _ => by simp only [h1 j, ↓reduceIte]]
        simp only [h2, ↓reduceIte]; ring
      · have hs_lt : s'.val < N_t + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp s'.isLt) hsl
        let s'' : Fin (N_t + 1) := ⟨s'.val, hs_lt⟩
        have hs_eq : s' = s''.castSucc := Fin.ext rfl
        have hs_last : s'.val ≤ (Fin.last N_t).val := Nat.le_of_lt_succ hs_lt
        have ih' := ih (fun t => f t.castSucc) s''
        have hsum_eq : (∑ j : Fin N_t, if s'.val ≤ j.castSucc.val then
            f j.castSucc.succ - f j.castSucc.castSucc else 0) =
            ∑ j : Fin N_t, if s''.val ≤ j.val then
              f j.succ.castSucc - f j.castSucc.castSucc else 0 :=
          Finset.sum_congr rfl fun j _ => rfl
        rw [hsum_eq, ih']
        simp only [hs_last, ↓reduceIte]
        have hfl : (Fin.last N_t).succ = Fin.last (N_t + 1) := Fin.ext rfl
        rw [hfl, show f s''.castSucc = f s' from congrArg f hs_eq.symm]
        ring
  unfold RowOldFiberTag
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 :
      (∑ x : Σ j : {j : Fin (Fintype.card J_sym) // s.val ≤ j.val},
          Fin ((B.a_yg y g').n j.1) × Fin (Module.finrank ℚ E),
        (Past.old A.m i₀ x_old (gridSlotWidth B) (gridSlotWidth_pos B)
          (rowOldFiberSlot B r z_eff h_fill s inc h_cand y ⟨g', .inl x⟩)).len) =
      (ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) -
        (ordinary B.p s - symVol A y g' s) := by
    rw [Fintype.sum_sigma]
    have hpt : ∀ j : {j : Fin (Fintype.card J_sym) // s.val ≤ j.val},
        (∑ pr : Fin ((B.a_yg y g').n j.1) × Fin (Module.finrank ℚ E),
          (Past.old A.m i₀ x_old (gridSlotWidth B) (gridSlotWidth_pos B)
            (rowOldFiberSlot B r z_eff h_fill s inc h_cand y ⟨g', .inl ⟨j, pr⟩⟩)).len) =
        PrimeSplit.increment (ordinary B.p) (symVol A y g') j.1 := by
      intro ⟨j, hj⟩
      rw [Fintype.sum_prod_type]
      have hlen : ∀ (i_f : Fin ((B.a_yg y g').n j)) (d_f : Fin (Module.finrank ℚ E)),
          (Past.old A.m i₀ x_old (gridSlotWidth B) (gridSlotWidth_pos B)
            (rowOldFiberSlot B r z_eff h_fill s inc h_cand y ⟨g', .inl ⟨⟨j, hj⟩, (i_f, d_f)⟩⟩)).len =
          (B.a_yg y g').w j i_f := by
        intro i_f d_f
        rw [Past.old_len]
        change Real.log (Real.exp (gridSlotWidth B
          (filler G m₁ (fillerCount A B.a_yg) (r, runFillerIdx A B.a_yg j y g' i_f d_f))) / 1) = _
        rw [div_one, Real.log_exp, gridSlotWidth_filler]
        unfold fillerWidth runFillerIdx
        rw [Equiv.symm_apply_apply]
        rfl
      simp_rw [hlen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      exact halloc_w g' j
    simp_rw [hpt]
    rw [← Finset.sum_subtype (p:=fun j : Fin (Fintype.card J_sym) => s.val ≤ j.val) (Finset.univ.filter fun j : Fin (Fintype.card J_sym) => s.val ≤ j.val)
      (fun _ => by simp) (fun j => PrimeSplit.increment (ordinary B.p) (symVol A y g') j)]
    rw [Finset.sum_filter]
    simpa only [PrimeSplit.increment] using
      htel (fun t => ordinary B.p t - symVol A y g' t) s
  have h2 :
      (∑ u_act : (if inc then ↥(symActive A y g' s) else PEmpty),
        (Past.old A.m i₀ x_old (gridSlotWidth B) (gridSlotWidth_pos B)
          (rowOldFiberSlot B r z_eff h_fill s inc h_cand y ⟨g', .inr (.inl u_act)⟩)).len) =
      if inc then symVol A y g' s else 0 := by
    cases inc with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      unfold symVol Placement.volume symPatterns meshPattern
      dsimp only
      refine Finset.sum_congr rfl fun u_m _ => ?_
      rw [Past.old_len]
      rfl
  have h3 :
      (∑ c : ↥(Pattern.common (symPatterns A y g')).points,
        (Past.old A.m i₀ x_old (gridSlotWidth B) (gridSlotWidth_pos B)
          (rowOldFiberSlot B r z_eff h_fill s inc h_cand y ⟨g', .inr (.inr (.inl c))⟩)).len) =
      ordinary B.p 0 := by
    have hpt : ∀ c : ↥(Pattern.common (symPatterns A y g')).points,
        (Past.old A.m i₀ x_old (gridSlotWidth B) (gridSlotWidth_pos B)
          (rowOldFiberSlot B r z_eff h_fill s inc h_cand y ⟨g', .inr (.inr (.inl c))⟩)).len =
        (Pattern.common (symPatterns A y g')).width
          (Pattern.common_lt (symPatterns A y g') B.hr_ord (mesh_start A.m _ B.hT)) c := by
      intro c
      rw [Past.old_len]
      change Real.log (Real.exp (gridSlotWidth B
        (filler G m₁ (fillerCount A B.a_yg) (r, commonFillerIdx A B.a_yg y g' c))) / 1) = _
      rw [div_one, Real.log_exp, gridSlotWidth_filler]
      unfold fillerWidth commonFillerIdx
      rw [Equiv.symm_apply_apply]
      rfl
    simp_rw [hpt]
    exact (Pattern.common (symPatterns A y g')).total
      (Pattern.common_lt (symPatterns A y g') B.hr_ord (mesh_start A.m _ B.hT))
  have h4 :
      (∑ r_run : RunIndex (B.a_yg y g').n (Module.finrank ℚ E) s,
        (Past.old A.m i₀ x_old (gridSlotWidth B) (gridSlotWidth_pos B)
          (rowOldFiberSlot B r z_eff h_fill s inc h_cand y ⟨g', .inr (.inr (.inr r_run))⟩)).len) =
      (ordinary B.p s - symVol A y g' s) - ordinary B.p 0 := by
    have hpt : ∀ r_run : RunIndex (B.a_yg y g').n (Module.finrank ℚ E) s,
        (Past.old A.m i₀ x_old (gridSlotWidth B) (gridSlotWidth_pos B)
          (rowOldFiberSlot B r z_eff h_fill s inc h_cand y ⟨g', .inr (.inr (.inr r_run))⟩)).len =
        (B.a_yg y g').width s r_run := by
      intro r_run
      rw [Past.old_len]
      change Real.log (Real.exp (gridSlotWidth B (filler G m₁ (fillerCount A B.a_yg)
        (r, runFillerIdx A B.a_yg (PrimeSplit.earlier s r_run.1) y g' r_run.2.1 r_run.2.2))) / 1) = _
      rw [div_one, Real.log_exp, gridSlotWidth_filler]
      unfold fillerWidth runFillerIdx
      rw [Equiv.symm_apply_apply]
      rfl
    simp_rw [hpt]
    have hfit := (B.a_yg y g').fit s Module.finrank_pos (symVol_zero A y g')
    linarith only [hfit]
  rw [h1, h2, h3, h4]
  ring

/-- Full old-fiber length sum over `OldFiberTag` equals `sheetOldVol B p_sel w.1 y`. -/
theorem oldFiberSlot_len_sum
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    {p_sel : Fin G} {a_base : History G (Fin m₁)} (hf : Filled p_sel.val a_base)
    (i_sel : Fin m₁) (u₀ : Fin (r₄Card J_sym n_coord))
    (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
    (i_sym : J_sym) (y : Parts X Z)
    (x_old : {j : Fin (G * (m₁ + fillerCount A B.a_yg)) //
      candidate G m₁ (fillerCount A B.a_yg) (p_sel, i_sel) < j} → ℝ) :
    (∑ tag : OldFiberTag B p_sel u₀ w i_sym y,
      (Past.old A.m (candidate G m₁ (fillerCount A B.a_yg) (p_sel, i_sel))
        x_old (gridSlotWidth B) (gridSlotWidth_pos B)
        (oldFiberSlot B hf i_sel u₀ w i_sym y tag)).len) =
      sheetOldVol B p_sel w.1 y := by
  unfold OldFiberTag oldFiberSlot sheetOldVol
  rw [Fintype.sum_sum_type, rowOldFiberSlot_len_sum]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  refine congrArg (_ + ·) ?_
  rw [Fintype.sum_sigma]
  let ze := fun r : {r : Fin G // r < p_sel} =>
    if symOf B.e_rk (w.1 r.1) = 0 then (⟨0, B.hm₁.pos⟩ : Fin m₁) else filledCandAt hf r
  have hpt : ∀ r : {r : Fin G // r < p_sel},
      (∑ t : RowOldFiberTag B (symOf B.e_rk (w.1 r.1)) true y,
        (Past.old A.m (candidate G m₁ (fillerCount A B.a_yg) (p_sel, i_sel))
          x_old (gridSlotWidth B) (gridSlotWidth_pos B)
          (rowOldFiberSlot B r.1 (ze r)
          (fun idx => candidate_lt_earlier_row r.2 i_sel (.inr idx)) (symOf B.e_rk (w.1 r.1))
          true (fun _ => candidate_lt_earlier_row r.2 i_sel (.inl (ze r))) y t)).len) =
      ∑ g' : Gal(E/ℚ),
        ((ordinary B.p (Fin.last (Fintype.card J_sym)) -
          symVol A y g' (Fin.last (Fintype.card J_sym))) +
          symVol A y g' (symOf B.e_rk (w.1 r.1))) := by
    intro r
    simpa using rowOldFiberSlot_len_sum B x_old r.1 (ze r)
          (fun idx => candidate_lt_earlier_row r.2 i_sel (.inr idx)) (symOf B.e_rk (w.1 r.1))
          true (fun _ => candidate_lt_earlier_row r.2 i_sel (.inl (ze r))) y
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p:=fun r : Fin G => r < p_sel) (fun _ => by simp)]
  exact Finset.sum_congr rfl fun r _ => hpt r

end
end Erdos137.FinalSheetAssembly

#print axioms Erdos137.FinalSheetAssembly.rowOldFiberSlot_len_sum
#print axioms Erdos137.FinalSheetAssembly.oldFiberSlot_len_sum
