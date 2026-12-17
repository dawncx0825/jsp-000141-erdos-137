import UpFinalSheetPartVol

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

/-- Nonnegativity and `(G : ℝ) ^ 80 / 2` bound for `sheetOldVol` once `(G + 1) * |Gal| * G ≤ G ^ 80`. -/
theorem sheetOldVol_abs_le
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (p_sel : Fin G) (w : Fin G → Fin (r₄Card J_sym n_coord)) (y : Parts X Z)
    (hgal_G : ((G + 1 : ℕ) : ℝ) * (Fintype.card (Gal(E/ℚ)) : ℝ) * (G : ℝ) ≤ (G : ℝ) ^ 80) :
    |sheetOldVol B p_sel w y| ≤ (G : ℝ) ^ 80 / 2 := by
  have hdiff_nn : ∀ g' : Gal(E/ℚ),
      0 ≤ ordinary B.p (Fin.last (Fintype.card J_sym)) -
        symVol A y g' (Fin.last (Fintype.card J_sym)) := by
    intro g'
    have hfit := (B.a_yg y g').fit (Fin.last _) Module.finrank_pos (symVol_zero A y g')
    have hr0 : 0 ≤ ordinary B.p 0 := B.hr_ord.le
    have hw_nn : 0 ≤ ∑ x : RunIndex (B.a_yg y g').n (Module.finrank ℚ E) (Fin.last _),
        (B.a_yg y g').width (Fin.last _) x :=
      Finset.sum_nonneg fun x _ => by
        unfold Allocation.width
        have hv := (B.a_yg y g').valid (PrimeSplit.earlier (Fin.last _) x.1) x.2.1
        exact (lt_of_le_of_lt (by positivity) (hv.2.2.1.trans_le hv.2.2.2.1)).le
    linarith only [hfit, hr0, hw_nn]
  have hvol_nn : ∀ (g' : Gal(E/ℚ)) (s : Fin (Fintype.card J_sym + 1)), 0 ≤ symVol A y g' s :=
    fun g' s => Finset.sum_nonneg fun u _ => (A.m.band u.1).len_pos.le
  have hterm_le : ∀ (g' : Gal(E/ℚ)) (s : Fin (Fintype.card J_sym + 1)),
      (ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) + symVol A y g' s ≤ (G : ℝ) / 2 := by
    intro g' s
    have hfits := (B.a_yg y g').fit s Module.finrank_pos (symVol_zero A y g')
    have hw_nn : 0 ≤ ∑ x : RunIndex (B.a_yg y g').n (Module.finrank ℚ E) s,
        (B.a_yg y g').width s x :=
      Finset.sum_nonneg fun x _ => by
        unfold Allocation.width
        have hv := (B.a_yg y g').valid (PrimeSplit.earlier s x.1) x.2.1
        exact (lt_of_le_of_lt (by positivity) (hv.2.2.1.trans_le hv.2.2.2.1)).le
    have hvs : symVol A y g' s ≤ ordinary B.p s := by linarith [B.hr_ord, hfits, hw_nn]
    have h1 := B.hord (Fin.last _)
    have h2 := B.hord s
    have h3 := hvol_nn g' (Fin.last _)
    linarith
  have hnn : 0 ≤ sheetOldVol B p_sel w y := by
    unfold sheetOldVol
    refine add_nonneg (Finset.sum_nonneg fun g' _ => hdiff_nn g')
      (Finset.sum_nonneg fun r _ => ?_)
    split_ifs
    · exact Finset.sum_nonneg fun g' _ => add_nonneg (hdiff_nn g') (hvol_nn g' _)
    · exact le_rfl
  rw [abs_of_nonneg hnn]
  unfold sheetOldVol
  have hp_le : (∑ g' : Gal(E/ℚ),
      (ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _))) ≤
      (Fintype.card (Gal(E/ℚ)) : ℝ) * ((G : ℝ) / 2) := by
    calc (∑ g' : Gal(E/ℚ), (ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)))
        ≤ ∑ _g' : Gal(E/ℚ), ((G : ℝ) / 2) :=
          Finset.sum_le_sum fun g' _ => by
            have := hterm_le g' 0; have := hvol_nn g' 0; linarith
      _ = (Fintype.card (Gal(E/ℚ)) : ℝ) * ((G : ℝ) / 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hr_le : (∑ r : Fin G, if r < p_sel then
      ∑ g' : Gal(E/ℚ), ((ordinary B.p (Fin.last _) - symVol A y g' (Fin.last _)) +
        symVol A y g' (symOf B.e_rk (w r))) else 0) ≤
      (G : ℝ) * ((Fintype.card (Gal(E/ℚ)) : ℝ) * ((G : ℝ) / 2)) := by
    calc _ ≤ ∑ _r : Fin G, ((Fintype.card (Gal(E/ℚ)) : ℝ) * ((G : ℝ) / 2)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          split_ifs
          · calc _ ≤ ∑ _g' : Gal(E/ℚ), ((G : ℝ) / 2) :=
                  Finset.sum_le_sum fun g' _ => hterm_le g' _
              _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
          · positivity
      _ = (G : ℝ) * ((Fintype.card (Gal(E/ℚ)) : ℝ) * ((G : ℝ) / 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ (Fintype.card (Gal(E/ℚ)) : ℝ) * ((G : ℝ) / 2) +
          (G : ℝ) * ((Fintype.card (Gal(E/ℚ)) : ℝ) * ((G : ℝ) / 2)) := add_le_add hp_le hr_le
    _ = (((G + 1 : ℕ) : ℝ) * (Fintype.card (Gal(E/ℚ)) : ℝ) * (G : ℝ)) / 2 := by
        push_cast; ring
    _ ≤ (G : ℝ) ^ 80 / 2 := div_le_div_of_nonneg_right hgal_G (by norm_num)

/-- Elementary `|WindowPrice.psi (Real.exp (-L))|` bound valid for ALL `L > 0` without case splits. -/
theorem abs_psi_exp_neg_le {L : ℝ} (hL : 0 < L) :
    |WindowPrice.psi (Real.exp (-L))| ≤
      (|1 - Real.eulerMascheroniConstant| + Real.log (1 + 1 / L) + 1) / 2 := by
  let z := Real.exp (-L)
  have hz_pos : 0 < z := Real.exp_pos (-L)
  have hz_lt1 : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz_lt1
  have hexpL_sub : L ≤ Real.exp L - 1 := by linarith [Real.add_one_le_exp L]
  have hexpL_pos : 0 < Real.exp L - 1 := lt_of_lt_of_le hL hexpL_sub
  have hz_mul : z * Real.exp L = 1 := by
    dsimp only [z]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1z_eq : (1 - z) * Real.exp L = Real.exp L - 1 := by
    rw [sub_mul, one_mul, hz_mul]
  have hterm_log : |Real.log (1 - z)| ≤ Real.log (1 + 1 / L) := by
    have hlog_neg : Real.log (1 - z) ≤ 0 := Real.log_nonpos h1z_pos.le (by linarith)
    rw [abs_of_nonpos hlog_neg, ← Real.log_inv]
    refine Real.log_le_log (inv_pos.mpr h1z_pos) ?_
    have hinv_eq : (1 - z)⁻¹ = 1 + 1 / (Real.exp L - 1) := by
      have hne1 : 1 - z ≠ 0 := h1z_pos.ne'
      have hne2 : Real.exp L - 1 ≠ 0 := hexpL_pos.ne'
      field_simp [hne1, hne2]
      linarith [h1z_eq]
    rw [hinv_eq]
    exact add_le_add_right (one_div_le_one_div_of_le hL hexpL_sub) 1
  have hterm_zlog : |z * Real.log z / (1 - z)| ≤ 1 := by
    have hlogz : Real.log z = -L := Real.log_exp (-L)
    have hquot : z * Real.log z / (1 - z) = -(L / (Real.exp L - 1)) := by
      rw [hlogz]
      have hne1 : 1 - z ≠ 0 := h1z_pos.ne'
      have hne2 : Real.exp L - 1 ≠ 0 := hexpL_pos.ne'
      field_simp [hne1, hne2]
      nlinarith [h1z_eq, hz_mul]
    rw [hquot, abs_neg, abs_of_pos (div_pos hL hexpL_pos)]
    exact (div_le_one hexpL_pos).mpr hexpL_sub
  unfold WindowPrice.psi
  change |(1 - Real.eulerMascheroniConstant - Real.log (1 - z) - z * Real.log z / (1 - z)) / 2| ≤ _
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have htri1 := abs_sub (1 - Real.eulerMascheroniConstant - Real.log (1 - z)) (z * Real.log z / (1 - z))
  have htri2 := abs_sub (1 - Real.eulerMascheroniConstant) (Real.log (1 - z))
  linarith

theorem abs_psi_band_le (D : Band) {L₀ : ℝ} (hL₀ : 0 < L₀) (hlen : L₀ ≤ D.len) :
    |WindowPrice.psi (D.lo / D.hi)| ≤
      (|1 - Real.eulerMascheroniConstant| + Real.log (1 + 1 / L₀) + 1) / 2 := by
  have hrat : D.lo / D.hi = Real.exp (-D.len) := by
    rw [Band.len_eq, neg_sub, Real.exp_sub, Real.exp_log D.hi_pos, Real.exp_log D.pos]
  rw [hrat]
  have hD_pos : 0 < D.len := lt_of_lt_of_le hL₀ hlen
  refine (abs_psi_exp_neg_le hD_pos).trans ?_
  gcongr

end
end Erdos137.FinalSheetAssembly

#print axioms Erdos137.FinalSheetAssembly.sheetOldVol_abs_le
#print axioms Erdos137.FinalSheetAssembly.abs_psi_exp_neg_le
#print axioms Erdos137.FinalSheetAssembly.abs_psi_band_le
