import UpFinalOpenVar
import UpFinalPlanPi
import UpFinalPlanAffine
import UpChebPriceTail
import PriceDifferent
import PriceKernel
import ScalarFrameFeeScale
import UpChebRealPools
import UpChebRealCycle

/-!
# Setup, Calibration, and Asymptotic Bounds for `UpFinalPlanJoint` / `UpFinalPlanSheet`

This module provides:
- **Part 1**: `sphereTerm_eq_diff`, `exists_large_split_place`, `closed_superset_nonempty`,
  `SplitKitBase` (`Pool.Kit` construction for any `n_kit` / `batch G`), `kitFieldCardBound`,
  `(a₀, b₀)` calibration bounds, `support_dvd_varUMod`, and `poolKit_fullExtent_le`.
- **Part 2**: `eventually_narrow`, `tendsto_pow_batch_exp_neg_log4`, `constFactory` (`partsCircuit`
  factory), `cirFallSum_constFactory_le`, `multiLeafFleet_err_crushed`, and
  `output_quote_constFactory_le`.
-/

namespace Erdos137.FinalPlanSetup

open NumberField Finset Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Transcendence.Arith
open Erdos137.Up Erdos137.Up.Calendar Erdos137.Price Erdos137.Relative
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.FinalOpen Erdos137.FinalPlan

open scoped Classical BigOperators Topology

noncomputable section
set_option autoImplicit false

/-! ## Part 1: Sphere Term, Split Places, `Pool.Kit`, and `(a₀, b₀)` Calibration -/

theorem sphereTerm_eq_diff {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field E] [NumberField E] [IsGalois ℚ E] [Algebra K E]
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
    (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Erdos137.Up.good K M) :
    Width.sphereTerm E = differentSum hζ / 2 - archConstant / 2 := by
  rw [Width.sphereTerm, different_total hζ hm hg hu, archConstant]

theorem exists_large_split_place {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (T : Finset (FinPlace K)) (u : ℝ) :
    ∃ v : FinPlace K,
      v ∉ T ∧ v.e = 1 ∧ v.f = 1 ∧ u < Real.log (v.resPrime.val : ℝ) := by
  obtain ⟨c, C, hc, hC, hs⟩ := Erdos137.PrimeSplit.many_eligible K
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp hs
  let u₀ := max U (max (Real.log (max 1 (Carry.support T : ℝ))) u + 1)
  obtain ⟨S, hcS, hS⟩ := hU u₀ (le_max_left _ _)
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty] at hcS
    simp only [Nat.cast_zero, zero_mul] at hcS
    have : 0 < c * Real.exp u₀ := mul_pos hc (Real.exp_pos _)
    linarith
  obtain ⟨p, hp⟩ := hS_ne
  obtain ⟨hexp, _, hElig⟩ := hS p hp
  have hu_lt : u < Real.log (p.val : ℝ) := by
    have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hu_u0 : u < u₀ := by
      linarith [le_max_right (Real.log (max 1 (Carry.support T : ℝ))) u,
        le_max_right U (max (Real.log (max 1 (Carry.support T : ℝ))) u + 1)]
    exact hu_u0.trans ((Real.lt_log_iff_exp_lt hp_pos).mpr hexp)
  have hsup_lt : (Carry.support T : ℝ) < p.val := by
    have h1 : Real.log (max 1 (Carry.support T : ℝ)) < u₀ := by
      linarith [le_max_left (Real.log (max 1 (Carry.support T : ℝ))) u,
        le_max_right U (max (Real.log (max 1 (Carry.support T : ℝ))) u + 1)]
    have h2 : max 1 (Carry.support T : ℝ) < Real.exp u₀ :=
      (Real.log_lt_iff_lt_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp h1
    exact (le_max_right 1 _).trans_lt (h2.trans hexp)
  obtain ⟨v, _, _, _, _, hve⟩ :=
    Erdos137.Scalar.Frame.Cold.Prior.cycles hElig (1 : Gal(K/ℚ))
  refine ⟨v 1, fun hvT => ?_, (hve 1).2.2.1, (hve 1).2.2.2.1, by rwa [(hve 1).1]⟩
  have hdvd : p.val ∣ Carry.support T := by
    rw [← (hve 1).1]
    exact Carry.support_dvd (v 1) hvT
  have hsup_pos : 0 < Carry.support T := Carry.support_pos T
  have hle : (p.val : ℝ) ≤ Carry.support T := by exact_mod_cast Nat.le_of_dvd hsup_pos hdvd
  linarith

theorem closed_superset_nonempty {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (T : Finset (FinPlace K)) :
    ∃ T_kit : Finset (FinPlace K),
      T ⊆ T_kit ∧ Carry.Closed T_kit ∧ Carry.support T ∣ Carry.support T_kit ∧ 2 ≤ Carry.support T_kit := by
  by_cases h2 : 2 ≤ Carry.support T
  · obtain ⟨T_kit, hsub, hcl, hsup⟩ := Carry.closed_superset T
    refine ⟨T_kit, hsub, hcl, ?_, ?_⟩
    · rw [hsup]
    · rwa [hsup]
  · obtain ⟨v₀, _, _, _, hv₀_gt⟩ := exists_large_split_place T 1
    obtain ⟨T_kit, hsub, hcl, hsup⟩ := Carry.closed_superset (T ∪ {v₀})
    have hv₀_in : v₀ ∈ T_kit := hsub (Finset.mem_union_right T (Finset.mem_singleton_self v₀))
    have hT_sub : T ⊆ T_kit := Finset.subset_union_left.trans hsub
    have hdvd_T : Carry.support T ∣ Carry.support T_kit := by
      unfold Carry.support
      exact Finset.prod_dvd_prod_of_subset _ _ _
        (Finset.image_subset_image (f := fun v : FinPlace K => v.resPrime.val) hT_sub)
    have hv₀_dvd : v₀.resPrime.val ∣ Carry.support T_kit := Carry.support_dvd v₀ hv₀_in
    have hv₀_two : 2 ≤ v₀.resPrime.val := v₀.resPrime.property.two_le
    refine ⟨T_kit, hT_sub, hcl, hdvd_T, hv₀_two.trans (Nat.le_of_dvd (Carry.support_pos T_kit) hv₀_dvd)⟩

/-- Uniform constant upper bound on `Real.log (Nat.card (Local.FieldAt (r.ctx.v i)))`,
independent of `n_kit, d_kit, a₀, b₀, G`. -/
def kitFieldCardBound {K : Type} [Field K] [NumberField K]
    (T_kit : Finset (FinPlace K)) (v_kit : FinPlace K) : ℝ :=
  ∑ i : Pool.Places T_kit, Real.log (Nat.card (Local.FieldAt (Pool.label v_kit T_kit i)))

theorem kitFieldCardBound_nonneg {K : Type} [Field K] [NumberField K]
    (T_kit : Finset (FinPlace K)) (v_kit : FinPlace K) :
    0 ≤ kitFieldCardBound T_kit v_kit := by
  refine Finset.sum_nonneg fun i _ => ?_
  have _ := Local.finite (Pool.label v_kit T_kit i)
  rw [Local.card]
  have hp : (1 : ℝ) ≤ ((Pool.label v_kit T_kit i).resPrime.val ^ (Pool.label v_kit T_kit i).f : ℕ) := by
    exact_mod_cast one_le_pow₀ (Pool.label v_kit T_kit i).resPrime.property.pos
  exact Real.log_nonneg hp

theorem kitFieldCardBound_spec {K : Type} [Field K] [NumberField K]
    {T_kit : Finset (FinPlace K)} {v_kit : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T_kit v_kit J₀ Z n d_kit C_kit ε_kit)
    (i : Pool.Places T_kit) :
    Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) ≤ kitFieldCardBound T_kit v_kit := by
  have heq : r.ctx.v i = Pool.label v_kit T_kit i := by rw [r.label_eq]
  rw [heq]
  refine Finset.single_le_sum (f := fun j => Real.log (Nat.card (Local.FieldAt (Pool.label v_kit T_kit j))))
    (fun j _ => ?_) (Finset.mem_univ i)
  have _ := Local.finite (Pool.label v_kit T_kit j)
  rw [Local.card]
  have hp : (1 : ℝ) ≤ ((Pool.label v_kit T_kit j).resPrime.val ^ (Pool.label v_kit T_kit j).f : ℕ) := by
    exact_mod_cast one_le_pow₀ (Pool.label v_kit T_kit j).resPrime.property.pos
  exact Real.log_nonneg hp

/-- Fixed parameters producing `Pool.Kit T_kit v_kit J₀ Z₀ n_kit d_kit C_kit 1` for all
sufficiently large `n_kit` (in particular `n_kit = batch G` eventually in `G`). -/
structure SplitKitBase (E J₀ : Type) [Field E] [NumberField E] [Fintype J₀]
    (T_kit : Finset (FinPlace E)) (Z₀ : ℕ) where
  v_kit : FinPlace E
  k_kit : ℕ
  C_kit : ℝ
  W_kit : ℝ
  closed : Carry.Closed T_kit
  sup_ge : 2 ≤ Carry.support T_kit
  hv_not : v_kit ∉ T_kit
  hv_e : v_kit.e = 1
  hv_f : v_kit.f = 1
  hk_pos : 0 < k_kit
  hC_pos : 0 < C_kit
  hlog_gt : 2 < Real.log (v_kit.resPrime.val : ℝ)
  hW_ratio : W_kit / Real.log (v_kit.resPrime.val : ℝ) <
    1 / (2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ))
  kits_spec : ∀ (n d : ℕ),
    Pool.denom J₀ Z₀ * d ≤ n → k_kit < n →
    W_kit ≤ Shear.unitWidth n d v_kit.resPrime.val →
    2 * (Module.finrank ℚ E : ℝ) * Shear.unitWidth n (Pool.denom J₀ Z₀ * d) v_kit.resPrime.val ≤
      Real.log v_kit.resPrime.val →
    (k_kit : ℝ) * Real.log v_kit.resPrime.val ≤ (1 : ℝ) / 3 * ((n : ℝ) - k_kit) →
    Nonempty (Pool.Kit T_kit v_kit J₀ Z₀ n d C_kit 1)

theorem denom_pos {J₀ : Type} [Fintype J₀] [Nonempty J₀] (Z₀ : ℕ) :
    0 < Pool.denom J₀ Z₀ := by
  have h : 0 < Erdos137.Scalar.Sink.smallLeaves J₀ Z₀ := by
    unfold Erdos137.Scalar.Sink.smallLeaves
    positivity
  unfold Pool.denom
  positivity

theorem exists_split_kit_base (E J₀ : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype J₀] [Nonempty J₀] (T_kit : Finset (FinPlace E))
    (hcl : Carry.Closed T_kit) (hsup : 2 ≤ Carry.support T_kit) (Z₀ : ℕ) :
    Nonempty (SplitKitBase E J₀ T_kit Z₀) := by
  obtain ⟨k_kit, hk_pos, C_kit, W_kit, hC_pos, hkits⟩ :=
    Pool.kits E (show (0 : ℝ) < 1 by norm_num)
  have hden_pos : (0 : ℝ) < (Pool.denom J₀ Z₀ : ℝ) := by exact_mod_cast denom_pos (J₀ := J₀) Z₀
  have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
  let thresh : ℝ := max 2 (2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ) * max 1 W_kit + 1)
  obtain ⟨v_kit, hv_not, hv_e, hv_f, hv_log⟩ := exists_large_split_place T_kit thresh
  have hlog2 : 2 < Real.log (v_kit.resPrime.val : ℝ) := (le_max_left _ _).trans_lt hv_log
  have hlog_pos : 0 < Real.log (v_kit.resPrime.val : ℝ) := lt_trans zero_lt_two hlog2
  have hW_lt : 2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ) * W_kit <
      Real.log (v_kit.resPrime.val : ℝ) := by
    have h1 : 2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ) * max 1 W_kit < thresh := by
      have := le_max_right (2 : ℝ) (2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ) * max 1 W_kit + 1)
      linarith
    have h2 : 2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ) * W_kit ≤
        2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ) * max 1 W_kit := by
      gcongr
      exact le_max_right _ _
    exact h2.trans_lt (h1.trans hv_log)
  have hW_ratio : W_kit / Real.log (v_kit.resPrime.val : ℝ) <
      1 / (2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ)) := by
    rw [div_lt_div_iff₀ hlog_pos (by positivity)]
    linarith
  refine ⟨⟨v_kit, k_kit, C_kit, W_kit, hcl, hsup, hv_not, hv_e, hv_f, hk_pos, hC_pos, hlog2, hW_ratio, ?_⟩⟩
  intro n d hd hkn hW hρ hδ
  exact hkits T_kit v_kit J₀ Z₀ n d hcl hv_not hv_e hv_f hd hkn hW hρ hδ

theorem SplitKitBase.build {E J₀ : Type} [Field E] [NumberField E]
    [Fintype J₀] [Nonempty J₀] {T_kit : Finset (FinPlace E)} {Z₀ : ℕ}
    (B : SplitKitBase E J₀ T_kit Z₀) (n_kit : ℕ)
    (hk_lt : B.k_kit < n_kit)
    (h_tail : (B.k_kit : ℝ) * Real.log (B.v_kit.resPrime.val : ℝ) ≤ (1 : ℝ) / 3 * ((n_kit : ℝ) - B.k_kit))
    (h_one : (1 : ℝ) ≤ (1 / (2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ))) * (n_kit : ℝ))
    (h_gap : (1 : ℝ) < (1 / (2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ)) -
        max 0 (B.W_kit / Real.log (B.v_kit.resPrime.val : ℝ))) * (n_kit : ℝ)) :
    ∃ d_kit : ℕ, 0 < d_kit ∧ Pool.denom J₀ Z₀ * d_kit ≤ n_kit ∧
      Nonempty (Pool.Kit T_kit B.v_kit J₀ Z₀ n_kit d_kit B.C_kit 1) := by
  have hlog_pos : 0 < Real.log (B.v_kit.resPrime.val : ℝ) := lt_trans zero_lt_two B.hlog_gt
  have hden_pos : (0 : ℝ) < (Pool.denom J₀ Z₀ : ℝ) := by exact_mod_cast denom_pos (J₀ := J₀) Z₀
  have hdeg_ge : (1 : ℝ) ≤ (Module.finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
  let α_lo : ℝ := max 0 (B.W_kit / Real.log (B.v_kit.resPrime.val : ℝ))
  let α_hi : ℝ := 1 / (2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ))
  let d_kit : ℕ := max 1 (Nat.ceil (α_lo * (n_kit : ℝ)))
  have hd_pos : 0 < d_kit := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd_hi : (d_kit : ℝ) ≤ α_hi * (n_kit : ℝ) := by
    have hceil : (Nat.ceil (α_lo * (n_kit : ℝ)) : ℝ) < α_lo * (n_kit : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    have h2 : α_lo * (n_kit : ℝ) + 1 ≤ α_hi * (n_kit : ℝ) := by
      dsimp only [α_lo, α_hi] at h_gap ⊢
      linarith
    have hmax : (d_kit : ℝ) = max (1 : ℝ) (Nat.ceil (α_lo * (n_kit : ℝ)) : ℝ) := by
      simp [d_kit, Nat.cast_max]
    rw [hmax]
    exact max_le h_one (hceil.le.trans h2)
  have hden_d : Pool.denom J₀ Z₀ * d_kit ≤ n_kit := by
    have h2deg : (2 : ℝ) ≤ 2 * (Module.finrank ℚ E : ℝ) := by linarith
    have hreal : (Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ) ≤ (n_kit : ℝ) := by
      have hd1 : (Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ) ≤
          (Pool.denom J₀ Z₀ : ℝ) * (α_hi * (n_kit : ℝ)) :=
        mul_le_mul_of_nonneg_left hd_hi hden_pos.le
      have hd2 : (Pool.denom J₀ Z₀ : ℝ) * (α_hi * (n_kit : ℝ)) =
          (n_kit : ℝ) / (2 * (Module.finrank ℚ E : ℝ)) := by
        dsimp only [α_hi]
        field_simp [hden_pos.ne']
      have hd3 : (n_kit : ℝ) / (2 * (Module.finrank ℚ E : ℝ)) ≤ (n_kit : ℝ) :=
        div_le_self (Nat.cast_nonneg _) (by linarith)
      exact hd1.trans (hd2.le.trans hd3)
    exact_mod_cast hreal
  have hW_le : B.W_kit ≤ Shear.unitWidth n_kit d_kit B.v_kit.resPrime.val := by
    have hn_pos : (0 : ℝ) < (n_kit : ℝ) := by exact_mod_cast lt_of_lt_of_le B.hk_pos hk_lt.le
    have hceil_le : α_lo * (n_kit : ℝ) ≤ (d_kit : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (α_lo * (n_kit : ℝ))))
    have hratio : B.W_kit / Real.log (B.v_kit.resPrime.val : ℝ) ≤ (d_kit : ℝ) / (n_kit : ℝ) :=
      le_trans (le_max_right (0 : ℝ) _) ((le_div_iff₀ hn_pos).mpr hceil_le)
    rw [Shear.unitWidth, ← div_le_iff₀ hlog_pos]
    exact hratio
  have hρ_le : 2 * (Module.finrank ℚ E : ℝ) *
      Shear.unitWidth n_kit (Pool.denom J₀ Z₀ * d_kit) B.v_kit.resPrime.val ≤
      Real.log B.v_kit.resPrime.val := by
    have hn_pos : (0 : ℝ) < (n_kit : ℝ) := by exact_mod_cast lt_of_lt_of_le B.hk_pos hk_lt.le
    rw [Shear.unitWidth, Nat.cast_mul]
    have h1 : 2 * (Module.finrank ℚ E : ℝ) * ((Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ) / (n_kit : ℝ)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hn_pos]
      calc 2 * (Module.finrank ℚ E : ℝ) * ((Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ))
          ≤ 2 * (Module.finrank ℚ E : ℝ) * ((Pool.denom J₀ Z₀ : ℝ) * (α_hi * (n_kit : ℝ))) := by
            gcongr
        _ = (n_kit : ℝ) := by
            dsimp only [α_hi]
            have hdeg_pos : (Module.finrank ℚ E : ℝ) ≠ 0 := by linarith
            field_simp [hden_pos.ne', hdeg_pos]
    calc 2 * (Module.finrank ℚ E : ℝ) * ((Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ) / (n_kit : ℝ) *
          Real.log (B.v_kit.resPrime.val : ℝ))
        = (2 * (Module.finrank ℚ E : ℝ) * ((Pool.denom J₀ Z₀ : ℝ) * (d_kit : ℝ) / (n_kit : ℝ))) *
            Real.log (B.v_kit.resPrime.val : ℝ) := by ring
      _ ≤ 1 * Real.log (B.v_kit.resPrime.val : ℝ) := mul_le_mul_of_nonneg_right h1 hlog_pos.le
      _ = Real.log (B.v_kit.resPrime.val : ℝ) := one_mul _
  exact ⟨d_kit, hd_pos, hden_d, B.kits_spec n_kit d_kit hden_d hk_lt hW_le hρ_le h_tail⟩

theorem tendsto_batch_atTop : Filter.Tendsto (fun G : ℕ => batch G) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hexp : Filter.Tendsto (fun G : ℕ => Real.exp ((Real.log (G : ℝ)) ^ 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp go)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hexp.eventually (Filter.eventually_ge_atTop (M : ℝ)))
  refine ⟨N, fun G hG => ?_⟩
  rw [← @Nat.cast_le ℝ]
  exact (hN G hG).trans (Nat.le_ceil _)

theorem eventually_batch_kit {E J₀ : Type} [Field E] [NumberField E]
    [Fintype J₀] [Nonempty J₀] {T_kit : Finset (FinPlace E)} {Z₀ : ℕ}
    (B : SplitKitBase E J₀ T_kit Z₀) :
    ∀ᶠ G : ℕ in atTop,
      ∃ d_kit : ℕ, 0 < d_kit ∧ Pool.denom J₀ Z₀ * d_kit ≤ batch G ∧
        Nonempty (Pool.Kit T_kit B.v_kit J₀ Z₀ (batch G) d_kit B.C_kit 1) := by
  have hden_pos : (0 : ℝ) < (Pool.denom J₀ Z₀ : ℝ) := by exact_mod_cast denom_pos (J₀ := J₀) Z₀
  have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
  let α_hi : ℝ := 1 / (2 * (Module.finrank ℚ E : ℝ) * (Pool.denom J₀ Z₀ : ℝ))
  let α_lo : ℝ := max 0 (B.W_kit / Real.log (B.v_kit.resPrime.val : ℝ))
  have hα_pos : 0 < α_hi - α_lo := by
    have hhi_pos : 0 < α_hi := by positivity
    exact sub_pos.mpr (max_lt hhi_pos B.hW_ratio)
  have hα_hi_pos : 0 < α_hi := by positivity
  let M_nat : ℕ := max (B.k_kit + 1)
    (max (Nat.ceil ((B.k_kit : ℝ) + 3 * ((B.k_kit : ℝ) * Real.log (B.v_kit.resPrime.val : ℝ))))
      (max (Nat.ceil (1 / α_hi)) (Nat.ceil (2 / (α_hi - α_lo)))))
  filter_upwards [tendsto_batch_atTop.eventually (Filter.eventually_ge_atTop M_nat)] with G hG
  have hG1 : B.k_kit < batch G := by
    have := le_trans (le_max_left _ _) hG
    omega
  have hG2 : (B.k_kit : ℝ) * Real.log (B.v_kit.resPrime.val : ℝ) ≤ (1 : ℝ) / 3 * ((batch G : ℝ) - B.k_kit) := by
    have hle := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hG
    have hr : (B.k_kit : ℝ) + 3 * ((B.k_kit : ℝ) * Real.log (B.v_kit.resPrime.val : ℝ)) ≤ (batch G : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hle)
    linarith
  have hG3 : (1 : ℝ) ≤ α_hi * (batch G : ℝ) := by
    have hle := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hG
    have hr : 1 / α_hi ≤ (batch G : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
    exact (div_le_iff₀' hα_hi_pos).mp hr
  have hG4 : (1 : ℝ) < (α_hi - α_lo) * (batch G : ℝ) := by
    have hle := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hG
    have hr : 2 / (α_hi - α_lo) ≤ (batch G : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have h2 : (2 : ℝ) ≤ (α_hi - α_lo) * (batch G : ℝ) := (div_le_iff₀' hα_pos).mp hr
    linarith
  exact B.build (batch G) hG1 hG2 hG3 hG4

/-- Coordinate-sum expectation lemma over `(Fin G → Fin r₄)`. -/
theorem expect_pi_coord {G r₄ : ℕ} [NeZero r₄] (p : Fin G) (g : Fin r₄ → ℝ) :
    (𝔼 q : Fin G → Fin r₄, g (q p)) = 𝔼 j : Fin r₄, g j := by
  let e := (Equiv.piSplitAt p (fun _ : Fin G => Fin r₄)).symm
  have hsum : (∑ q : Fin G → Fin r₄, g (q p)) =
      (Fintype.card (∀ q : {q : Fin G // q ≠ p}, Fin r₄) : ℝ) * ∑ j : Fin r₄, g j := by
    rw [← Fintype.sum_equiv e (fun x => g x.1) (fun q => g (q p)) fun x => by simp [e]]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card (Fin G → Fin r₄) : ℝ) =
      (Fintype.card (∀ q : {q : Fin G // q ≠ p}, Fin r₄) : ℝ) * (Fintype.card (Fin r₄) : ℝ) := by
    rw [← Fintype.card_congr e, Fintype.card_prod]
    push_cast
    ring
  have hrest_pos : (0 : ℝ) < Fintype.card (∀ q : {q : Fin G // q ≠ p}, Fin r₄) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum, hcard]
  field_simp [hrest_pos.ne']

theorem expect_pi_sum {G r₄ : ℕ} [NeZero r₄] (f : Fin G → Fin r₄ → ℝ) :
    (Finset.univ.expect fun q : Fin G → Fin r₄ => ∑ p : Fin G, f p (q p)) =
      ∑ p : Fin G, (Finset.univ.expect fun j : Fin r₄ => f p j) := by
  have h1 : (Finset.univ.expect fun q : Fin G → Fin r₄ => ∑ p : Fin G, f p (q p)) =
      ∑ p : Fin G, (Finset.univ.expect fun q : Fin G → Fin r₄ => f p (q p)) := by
    simp_rw [Finset.expect_eq_sum_div_card]
    rw [← Finset.sum_div, Finset.sum_comm]
  rw [h1]
  exact Finset.sum_congr rfl fun p _ => expect_pi_coord p (f p)

/-- Constant `b₀` coordinate choice ensuring `support T_kit` power divisibility. -/
def coordB {G r₄ : ℕ} (b_min : ℕ) : (Fin G → Fin r₄) → ℕ := fun _ => b_min

/-- Calibrated `a₀` coordinate choice matching row weights `w_row` up to one `denom * log p_v` step. -/
def coordA {G r₄ : ℕ} (denom p_v : ℕ) (W_lo W_shift : ℝ)
    (w_row : Fin G → Fin r₄ → ℝ) (q : Fin G → Fin r₄) : ℕ :=
  1 + Nat.floor (((∑ p : Fin G, (w_row p (q p) + W_lo)) + W_shift) /
    ((denom : ℝ) * Real.log (p_v : ℝ)))

theorem coordA_pos {G r₄ : ℕ} (denom p_v : ℕ) (W_lo W_shift : ℝ)
    (w_row : Fin G → Fin r₄ → ℝ) (q : Fin G → Fin r₄) :
    0 < coordA denom p_v W_lo W_shift w_row q := by
  unfold coordA
  omega

theorem amount_calibrated {E J₀ : Type} [Field E] [NumberField E] [Fintype J₀] [Nonempty J₀]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {Z₀ n_kit d_kit G r₄ b_min : ℕ} [NeZero r₄]
    (hlog_pos : 0 < Real.log (v_kit.resPrime.val : ℝ))
    (W_lo W_shift : ℝ) (hW_shift : 0 ≤ W_shift)
    (w_row : Fin G → Fin r₄ → ℝ) (hw_lo : ∀ p j, 0 ≤ w_row p j + W_lo) :
    let denom_val := Pool.denom J₀ Z₀
    let step_v := (denom_val : ℝ) * Real.log (v_kit.resPrime.val : ℝ)
    let a₀ := coordA denom_val v_kit.resPrime.val W_lo W_shift w_row
    let b₀ := coordB (G := G) (r₄ := r₄) b_min
    let w := fun q : Fin G → Fin r₄ => ∑ p : Fin G, (w_row p (q p) + W_lo)
    let B_const := (denom_val * b_min : ℝ) * Real.log (Carry.support T_kit : ℝ) +
      Shear.unitWidth n_kit (denom_val * d_kit) v_kit.resPrime.val + W_shift
    (∀ q : Fin G → Fin r₄,
      w q + B_const < Pool.amount v_kit T_kit n_kit (denom_val * d_kit) (denom_val * a₀ q) (denom_val * b₀ q) ∧
      Pool.amount v_kit T_kit n_kit (denom_val * d_kit) (denom_val * a₀ q) (denom_val * b₀ q) ≤
        w q + B_const + step_v) ∧
    (∀ q : Fin G → Fin r₄,
      |(Pool.amount v_kit T_kit n_kit (denom_val * d_kit) (denom_val * a₀ q) (denom_val * b₀ q) - w q) -
        (Finset.univ.expect fun q' : Fin G → Fin r₄ =>
          Pool.amount v_kit T_kit n_kit (denom_val * d_kit) (denom_val * a₀ q') (denom_val * b₀ q') - w q')| ≤
        step_v) := by
  intro denom_val step_v a₀ b₀ w B_const
  have hden_pos : (0 : ℝ) < (denom_val : ℝ) := by exact_mod_cast denom_pos (J₀ := J₀) Z₀
  have hstep_pos : 0 < step_v := mul_pos hden_pos hlog_pos
  have hpv_pos : (0 : ℝ) < (v_kit.resPrime.val : ℝ) := by exact_mod_cast v_kit.resPrime.property.pos
  have hsup_pos : (0 : ℝ) < (Carry.support T_kit : ℝ) := by exact_mod_cast Carry.support_pos T_kit
  have hpt : ∀ q : Fin G → Fin r₄,
      w q + B_const < Pool.amount v_kit T_kit n_kit (denom_val * d_kit) (denom_val * a₀ q) (denom_val * b₀ q) ∧
      Pool.amount v_kit T_kit n_kit (denom_val * d_kit) (denom_val * a₀ q) (denom_val * b₀ q) ≤
        w q + B_const + step_v := by
    intro q
    have hw_nn : 0 ≤ w q + W_shift :=
      add_nonneg (Finset.sum_nonneg fun p _ => hw_lo p (q p)) hW_shift
    have hy_nn : 0 ≤ (w q + W_shift) / step_v := div_nonneg hw_nn hstep_pos.le
    have hfl_lt : (w q + W_shift) / step_v < (a₀ q : ℝ) := by
      dsimp only [a₀, coordA]
      rw [Nat.cast_add, Nat.cast_one, add_comm 1]
      exact Nat.lt_floor_add_one _
    have hfl_le : (a₀ q : ℝ) ≤ (w q + W_shift) / step_v + 1 := by
      dsimp only [a₀, coordA]
      rw [Nat.cast_add, Nat.cast_one, add_comm 1]
      linarith [Nat.floor_le hy_nn]
    have ha_eq : (denom_val * a₀ q : ℝ) * Real.log (v_kit.resPrime.val : ℝ) = (a₀ q : ℝ) * step_v := by
      dsimp only [step_v]
      ring
    have hlo_a : w q + W_shift < (denom_val * a₀ q : ℝ) * Real.log (v_kit.resPrime.val : ℝ) := by
      rw [ha_eq, ← div_lt_iff₀ hstep_pos]
      exact hfl_lt
    have hhi_a : (denom_val * a₀ q : ℝ) * Real.log (v_kit.resPrime.val : ℝ) ≤ w q + W_shift + step_v := by
      rw [ha_eq]
      have hmul := mul_le_mul_of_nonneg_right hfl_le hstep_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hstep_pos.ne', one_mul] at hmul
    have ham : Pool.amount v_kit T_kit n_kit (denom_val * d_kit) (denom_val * a₀ q) (denom_val * b₀ q) =
        (denom_val * a₀ q : ℝ) * Real.log (v_kit.resPrime.val : ℝ) +
          (denom_val * b_min : ℝ) * Real.log (Carry.support T_kit : ℝ) +
          Shear.unitWidth n_kit (denom_val * d_kit) v_kit.resPrime.val := by
      rw [Pool.amount, Pool.modulus, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      rw [Real.log_mul (pow_ne_zero _ hpv_pos.ne') (pow_ne_zero _ hsup_pos.ne')]
      rw [Real.log_pow, Real.log_pow]
      dsimp only [b₀, coordB]
      push_cast
      ring
    rw [ham]
    dsimp only [B_const]
    constructor <;> linarith
  refine ⟨hpt, fun q => ?_⟩
  let D : (Fin G → Fin r₄) → ℝ := fun q' =>
    Pool.amount v_kit T_kit n_kit (denom_val * d_kit) (denom_val * a₀ q') (denom_val * b₀ q') - w q'
  have hD_pt : ∀ q', B_const < D q' ∧ D q' ≤ B_const + step_v := fun q' => by
    obtain ⟨h1, h2⟩ := hpt q'
    dsimp only [D]
    constructor <;> linarith
  have hD_exp_lo : B_const ≤ Finset.univ.expect D := by
    calc B_const = Finset.univ.expect (fun _ : Fin G → Fin r₄ => B_const) :=
          (Finset.expect_const Finset.univ_nonempty B_const).symm
      _ ≤ Finset.univ.expect D := Finset.expect_le_expect fun q' _ => (hD_pt q').1.le
  have hD_exp_hi : Finset.univ.expect D ≤ B_const + step_v := by
    calc Finset.univ.expect D ≤ Finset.univ.expect (fun _ : Fin G → Fin r₄ => B_const + step_v) :=
          Finset.expect_le_expect fun q' _ => (hD_pt q').2
      _ = B_const + step_v := Finset.expect_const Finset.univ_nonempty (B_const + step_v)
  have h1 : B_const ≤ D q := (hD_pt q).1.le
  have h2 : D q ≤ B_const + step_v := (hD_pt q).2
  change |D q - Finset.univ.expect D| ≤ step_v
  exact abs_le.mpr ⟨by linarith only [h1, hD_exp_hi], by linarith only [h2, hD_exp_lo]⟩

theorem support_dvd_varUMod {E J₀ : Type} [Field E] [NumberField E] [Fintype J₀] [Nonempty J₀]
    {T T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {Z₀ n_kit d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r : Pool.Kit T_kit v_kit J₀ Z₀ n_kit d_kit C_kit ε_kit)
    (hsub : Carry.support T ∣ Carry.support T_kit)
    {a₀ b₀ : ℕ} {m_exp : ℕ} (hm : m_exp ≤ Pool.denom J₀ Z₀ * b₀) (j : Fin n_kit) :
    Carry.support T ^ m_exp ∣ multiLeaf_uMod r a₀ b₀ j := by
  dsimp only [multiLeaf_uMod, Pool.widths, Context.width]
  refine dvd_mul_of_dvd_left ?_ _
  dsimp only [Pool.modulus]
  refine dvd_mul_of_dvd_right ?_ _
  exact (pow_dvd_pow (Carry.support T) hm).trans (pow_dvd_pow_of_dvd hsub _)

theorem poolKit_fullExtent_le {E J₀ : Type} [Field E] [NumberField E] [Fintype J₀]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {Z₀ n_kit d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r : Pool.Kit T_kit v_kit J₀ Z₀ n_kit d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T_kit) :
    let M_mult := 1 + ∑ t_i : ↥T_kit, Carry.multiplicity T_kit t_i.val
    poolKit_fullExtent r a₀ b₀ i ≤
      (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + d_kit) := by
  intro M_mult
  cases i with
  | inl g =>
      dsimp only [poolKit_fullExtent, Pool.depths, Context.layers, Pool.orders, Sum.elim_inl]
      have hM : 1 ≤ M_mult := Nat.le_add_right _ _
      split_ifs
      · calc n_kit * (Pool.denom J₀ Z₀ * a₀) + Pool.denom J₀ Z₀ * d_kit
            = n_kit * 1 * Pool.denom J₀ Z₀ * a₀ + 1 * Pool.denom J₀ Z₀ * d_kit := by ring
          _ ≤ n_kit * M_mult * Pool.denom J₀ Z₀ * a₀ + M_mult * Pool.denom J₀ Z₀ * d_kit := by gcongr
          _ ≤ (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * a₀ +
                (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * d_kit := by
              refine Nat.add_le_add ?_ ?_
              · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ n_kit)))
              · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                  (Nat.le_mul_of_pos_left _ (Nat.succ_pos n_kit)))
          _ ≤ (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + d_kit) := by
              simp only [Nat.mul_add]
              omega
      · calc n_kit * (Pool.denom J₀ Z₀ * a₀) + 0
            = n_kit * 1 * Pool.denom J₀ Z₀ * a₀ := by ring
          _ ≤ n_kit * M_mult * Pool.denom J₀ Z₀ * a₀ := by gcongr
          _ ≤ (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + d_kit) := by
              calc n_kit * M_mult * Pool.denom J₀ Z₀ * a₀
                  ≤ (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * a₀ :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ n_kit)))
                _ ≤ (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + d_kit) :=
                    Nat.mul_le_mul_left _ (by omega)
  | inr t_i =>
      dsimp only [poolKit_fullExtent, Pool.depths, Context.layers, Pool.orders, Sum.elim_inr]
      have hM : 1 ≤ M_mult := Nat.le_add_right _ _
      have hmult : Carry.multiplicity T_kit t_i.val ≤ M_mult :=
        (Finset.single_le_sum (f := fun j : ↥T_kit => Carry.multiplicity T_kit j.val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t_i)).trans (Nat.le_add_left _ _)
      split_ifs
      · calc n_kit * (Carry.multiplicity T_kit t_i.val * (Pool.denom J₀ Z₀ * b₀)) +
              Pool.denom J₀ Z₀ * d_kit
            = n_kit * Carry.multiplicity T_kit t_i.val * Pool.denom J₀ Z₀ * b₀ +
                1 * Pool.denom J₀ Z₀ * d_kit := by ring
          _ ≤ n_kit * M_mult * Pool.denom J₀ Z₀ * b₀ + M_mult * Pool.denom J₀ Z₀ * d_kit := by gcongr
          _ ≤ (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * b₀ +
                (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * d_kit := by
              refine Nat.add_le_add ?_ ?_
              · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ n_kit)))
              · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                  (Nat.le_mul_of_pos_left _ (Nat.succ_pos n_kit)))
          _ ≤ (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + d_kit) := by
              simp only [Nat.mul_add]
              omega
      · calc n_kit * (Carry.multiplicity T_kit t_i.val * (Pool.denom J₀ Z₀ * b₀)) + 0
            = n_kit * Carry.multiplicity T_kit t_i.val * Pool.denom J₀ Z₀ * b₀ := by ring
          _ ≤ n_kit * M_mult * Pool.denom J₀ Z₀ * b₀ := by gcongr
          _ ≤ (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + d_kit) := by
              calc n_kit * M_mult * Pool.denom J₀ Z₀ * b₀
                  ≤ (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * b₀ :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
                _ ≤ (n_kit + 1) * M_mult * Pool.denom J₀ Z₀ * (a₀ + b₀ + d_kit) :=
                    Nat.mul_le_mul_left _ (by omega)

/-! ## Part 2: Asymptotic Decay, `partsCircuit`, `cirFallSum`, `multiLeafFleet.err`, and `Output.scaled` -/

theorem tendsto_rpow_mul_exp_neg_log4 (p_pow c : ℝ) (hc : 0 < c) :
    Tendsto (fun G : ℕ => (G : ℝ) ^ p_pow * Real.exp (-c * (Real.log (G : ℝ)) ^ 4)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun G => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.exp_pos _).le) ?_ (tendsto_exp_neg_atTop_nhds_zero.comp go)
  let M_g := max 1 ((|p_pow| + 1) / c)
  filter_upwards [go.eventually (eventually_ge_atTop M_g), eventually_gt_atTop (1 : ℕ)] with G hG hG1
  have hGpos : (0 : ℝ) < G := by positivity
  have hlog_ge1 : 1 ≤ Real.log (G : ℝ) := (le_max_left _ _).trans hG
  have hlog_gec : (|p_pow| + 1) / c ≤ Real.log (G : ℝ) := (le_max_right _ _).trans hG
  have hcmul : |p_pow| + 1 ≤ c * Real.log (G : ℝ) := (div_le_iff₀' hc).mp hlog_gec
  have hquad : (|p_pow| + 1) * Real.log (G : ℝ) ≤ c * (Real.log (G : ℝ)) ^ 4 := by
    calc (|p_pow| + 1) * Real.log (G : ℝ)
        ≤ (c * Real.log (G : ℝ)) * Real.log (G : ℝ) :=
          mul_le_mul_of_nonneg_right hcmul (by linarith)
      _ = (c * (Real.log (G : ℝ)) ^ 2) * 1 := by ring
      _ ≤ (c * (Real.log (G : ℝ)) ^ 2) * (Real.log (G : ℝ)) ^ 2 := by
          gcongr
          exact one_le_pow₀ hlog_ge1
      _ = c * (Real.log (G : ℝ)) ^ 4 := by ring
  have hp_le : p_pow * Real.log (G : ℝ) ≤ |p_pow| * Real.log (G : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self p_pow) (by linarith)
  rw [Real.rpow_def_of_pos hGpos, ← Real.exp_add]
  change Real.exp (Real.log (G : ℝ) * p_pow + -c * (Real.log (G : ℝ)) ^ 4) ≤ Real.exp (-Real.log (G : ℝ))
  rw [Real.exp_le_exp]
  linarith

theorem batch_le_exp_add_one (G : ℕ) :
    (batch G : ℝ) ≤ Real.exp ((Real.log (G : ℝ)) ^ 2) + 1 :=
  (Nat.ceil_lt_add_one (Real.exp_pos _).le).le

theorem tendsto_batch_pow_mul_exp_neg_log4 (k : ℕ) (p_pow c : ℝ) (hc : 0 < c) :
    Tendsto (fun G : ℕ => (G : ℝ) ^ p_pow * (batch G : ℝ) ^ k *
      Real.exp (-c * (Real.log (G : ℝ)) ^ 4)) atTop (𝓝 0) := by
  have h0 := (tendsto_rpow_mul_exp_neg_log4 p_pow (c / 2) (by positivity)).const_mul ((2 : ℝ) ^ k)
  rw [mul_zero] at h0
  refine squeeze_zero' (Eventually.of_forall fun G => by positivity) ?_ h0
  filter_upwards [go.eventually (eventually_ge_atTop (max 1 (Real.sqrt (2 * (k : ℝ) / c)))),
      eventually_gt_atTop (0 : ℕ)] with G hG hG0
  have hlog1 : 1 ≤ Real.log (G : ℝ) := (le_max_left _ _).trans hG
  have hexp1 : 1 ≤ Real.exp ((Real.log (G : ℝ)) ^ 2) := Real.one_le_exp (sq_nonneg _)
  have hb_le : (batch G : ℝ) ≤ 2 * Real.exp ((Real.log (G : ℝ)) ^ 2) := by
    linarith [batch_le_exp_add_one G]
  have hbk_le : (batch G : ℝ) ^ k ≤ (2 : ℝ) ^ k * Real.exp ((k : ℝ) * (Real.log (G : ℝ)) ^ 2) := by
    calc (batch G : ℝ) ^ k ≤ (2 * Real.exp ((Real.log (G : ℝ)) ^ 2)) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le k
      _ = (2 : ℝ) ^ k * (Real.exp ((Real.log (G : ℝ)) ^ 2)) ^ k := mul_pow _ _ _
      _ = (2 : ℝ) ^ k * Real.exp ((k : ℝ) * (Real.log (G : ℝ)) ^ 2) := by
            rw [← Real.exp_nat_mul]
  have hsqrt : Real.sqrt (2 * (k : ℝ) / c) ≤ Real.log (G : ℝ) := (le_max_right _ _).trans hG
  have hsq : 2 * (k : ℝ) / c ≤ (Real.log (G : ℝ)) ^ 2 := by
    calc 2 * (k : ℝ) / c = (Real.sqrt (2 * (k : ℝ) / c)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (Real.log (G : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hk_le : (k : ℝ) * (Real.log (G : ℝ)) ^ 2 ≤ (c / 2) * (Real.log (G : ℝ)) ^ 4 := by
    have hmul : 2 * (k : ℝ) ≤ (Real.log (G : ℝ)) ^ 2 * c := (div_le_iff₀ hc).mp hsq
    calc (k : ℝ) * (Real.log (G : ℝ)) ^ 2
        ≤ (c / 2 * (Real.log (G : ℝ)) ^ 2) * (Real.log (G : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (c / 2) * (Real.log (G : ℝ)) ^ 4 := by ring
  calc (G : ℝ) ^ p_pow * (batch G : ℝ) ^ k * Real.exp (-c * (Real.log (G : ℝ)) ^ 4)
      ≤ (G : ℝ) ^ p_pow * ((2 : ℝ) ^ k * Real.exp ((k : ℝ) * (Real.log (G : ℝ)) ^ 2)) *
          Real.exp (-c * (Real.log (G : ℝ)) ^ 4) := by
        gcongr
    _ = (2 : ℝ) ^ k * ((G : ℝ) ^ p_pow *
          (Real.exp ((k : ℝ) * (Real.log (G : ℝ)) ^ 2) * Real.exp (-c * (Real.log (G : ℝ)) ^ 4))) := by
        ring
    _ ≤ (2 : ℝ) ^ k * ((G : ℝ) ^ p_pow * Real.exp (-(c / 2) * (Real.log (G : ℝ)) ^ 4)) := by
        rw [← Real.exp_add]
        gcongr
        linarith

def etaCirc (G : ℕ) : ℝ := Real.exp (-(Real.log (G : ℝ)) ^ 4)
def ellCirc (G : ℕ) : ℝ := 32 * (Real.log (G : ℝ)) ^ 4
def heightCirc (G : ℕ) : ℝ := (G : ℝ) ^ 320 * (batch G : ℝ)

theorem etaCirc_pos (G : ℕ) : 0 < etaCirc G := Real.exp_pos _

theorem eventually_narrow (D : ℕ) :
    ∀ᶠ G : ℕ in atTop, Narrow (etaCirc G) D := by
  have ht : Tendsto (fun G : ℕ => ((D : ℝ) + 1) ^ 2 * etaCirc G) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_log4 0 1 zero_lt_one).const_mul (((D : ℝ) + 1) ^ 2)
    simpa [etaCirc] using h0
  have ht1 : Tendsto (fun G : ℕ => etaCirc G) atTop (𝓝 0) := by
    have h0 := tendsto_rpow_mul_exp_neg_log4 0 1 zero_lt_one
    simpa [etaCirc] using h0
  filter_upwards [ht.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      ht1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with G hnear hsmall
  exact ⟨etaCirc_pos G, hsmall, by simpa using hnear⟩

theorem gateCount_leaf {K P : Type} [Field K] {n d : ℕ} {e : ℝ} {weight : P → ℝ}
    {I : P → Fin n → Sector} {J : Sector} (l : P) (hw : weight l = 1 / (2 : ℝ) ^ d)
    (hi : ∀ i, I l i = J) (M : Fin n → Vec K n) :
    gateCount (Circuit.leaf (K := K) (e := e) l hw hi M) = 0 := rfl

theorem gateCount_gate {K P : Type} [Field K] {n d : ℕ} {e : ℝ} {weight : P → ℝ}
    {I : P → Fin n → Sector} {T U : Finset P} (a : OAI.NumberTheory.Beal.Angle)
    (he : a.η ≤ e) (hd : Disjoint T U)
    (left : Circuit K P n e weight I (d + 1) T a.left)
    (right : Circuit K P n e weight I (d + 1) U a.right) (B : Bil K n) :
    gateCount (Circuit.gate a he hd left right B) = gateCount left + gateCount right + 1 := rfl

theorem gateCount_le_card {K P : Type} [Field K] {n : ℕ} {e : ℝ} {w : P → ℝ}
    {I : P → Fin n → Sector} :
    ∀ {d : ℕ} {T_s : Finset P} {J : Sector} (C : Circuit K P n e w I d T_s J),
      gateCount C + 1 ≤ T_s.card
  | _, _, _, .leaf l hw hi M => by
      rw [gateCount_leaf, Finset.card_singleton]
  | _, _, _, .gate a he hd left right B => by
      have ihl := gateCount_le_card left
      have ihr := gateCount_le_card right
      rw [gateCount_gate, Finset.card_union_of_disjoint hd]
      omega

def partsDepthBound (X Z₀ : ℕ) : ℕ :=
  Finset.univ.sup (fun l : Parts X Z₀ => Nat.clog 2 (Nat.ceil ((portion l)⁻¹)))

theorem circuitMaxDepth_le_partsDepthBound {K : Type} [Field K] {X Z₀ n : ℕ} {e : ℝ}
    {I : Parts X Z₀ → Fin n → Sector} :
    ∀ {d : ℕ} {T_s : Finset (Parts X Z₀)} {J : Sector}
      (C : Circuit K (Parts X Z₀) n e portion I d T_s J),
      circuitMaxDepth C ≤ partsDepthBound X Z₀
  | d, _, _, .leaf l hw _ _ => by
      rw [circuitMaxDepth]
      have hpos := portion_pos l
      have hinv : (2 : ℝ) ^ d = (portion l)⁻¹ := by
        rw [hw, one_div, inv_inv]
      have hceil : 2 ^ d ≤ Nat.ceil ((portion l)⁻¹) := by
        rw [← @Nat.cast_le ℝ]; push_cast; rw [hinv]; exact Nat.le_ceil _
      have hd_le : d ≤ Nat.clog 2 (Nat.ceil ((portion l)⁻¹)) := by
        by_contra hlt
        have h1 : Nat.clog 2 (Nat.ceil ((portion l)⁻¹)) < d := Nat.lt_of_not_ge hlt
        have hpow : 2 ^ Nat.clog 2 (Nat.ceil ((portion l)⁻¹)) < 2 ^ d :=
          Nat.pow_lt_pow_right (by norm_num) h1
        have hclog := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil ((portion l)⁻¹))
        omega
      exact hd_le.trans (Finset.le_sup (f := fun j : Parts X Z₀ => Nat.clog 2 (Nat.ceil ((portion j)⁻¹)))
        (Finset.mem_univ l))
  | _, _, _, .gate _ _ _ left right _ => by
      rw [circuitMaxDepth]
      exact max_le (circuitMaxDepth_le_partsDepthBound left) (circuitMaxDepth_le_partsDepthBound right)

theorem circuitWidth_leaf {K P S₁ : Type} [Field K] [Fintype S₁]
    {n : ℕ} {e : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    (b : Module.Basis S₁ ℤ (𝓞 K)) (Y : P → ℝ) (ℓ : ℝ)
    {d : ℕ} {J : Sector} (l : P) (hw : weight l = 1 / (2 : ℝ) ^ d) (hi : ∀ i, I l i = J)
    (M : Fin n → Vec K n) :
    (Circuit.leaf (K := K) (e := e) l hw hi M).width b Y ℓ = Y l + Shadow.initial b M := rfl

theorem circuitWidth_gate {K P S₁ : Type} [Field K] [Fintype S₁]
    {n : ℕ} {e : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    (b : Module.Basis S₁ ℤ (𝓞 K)) (Y : P → ℝ) (ℓ : ℝ)
    {d : ℕ} {T U : Finset P} (a : OAI.NumberTheory.Beal.Angle) (he : a.η ≤ e) (hd : Disjoint T U)
    (left : Circuit K P n e weight I (d + 1) T a.left)
    (right : Circuit K P n e weight I (d + 1) U a.right) (B : Bil K n) :
    (Circuit.gate a he hd left right B).width b Y ℓ =
      left.width b Y ℓ + right.width b Y ℓ + Shadow.increment b B + 3 * ℓ := by
  change left.width b Y ℓ + right.width b Y ℓ + Shadow.increment b B + ℓ + ℓ + ℓ = _
  ring

theorem circuitWidth_mono {K P S₁ : Type} [Field K] [NumberField K] [Fintype S₁]
    {n : ℕ} {e : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    (b : Module.Basis S₁ ℤ (𝓞 K)) (Y₁ Y₂ : P → ℝ) (ℓ₁ ℓ₂ : ℝ)
    (hY : ∀ l, Y₁ l ≤ Y₂ l) (hℓ : ℓ₁ ≤ ℓ₂) :
    ∀ {d : ℕ} {T_s : Finset P} {J : Sector} (C : Circuit K P n e weight I d T_s J),
      C.width b Y₁ ℓ₁ ≤ C.width b Y₂ ℓ₂
  | _, _, _, .leaf l hw hi M => by
      rw [circuitWidth_leaf, circuitWidth_leaf]
      linarith [hY l]
  | _, _, _, .gate a he hd left right B => by
      rw [circuitWidth_gate, circuitWidth_gate]
      have il := circuitWidth_mono b Y₁ Y₂ ℓ₁ ℓ₂ hY hℓ left
      have ir := circuitWidth_mono b Y₁ Y₂ ℓ₁ ℓ₂ hY hℓ right
      linarith

theorem circuitWidth_const_add_eq {K P S₁ : Type} [Field K] [NumberField K] [Fintype S₁]
    {n : ℕ} {e : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    (b : Module.Basis S₁ ℤ (𝓞 K)) (Y₁ Y₂ : P → ℝ) (ℓ : ℝ) :
    ∀ {d : ℕ} {T_s : Finset P} {J : Sector} (C : Circuit K P n e weight I d T_s J),
      C.width b (fun l => Y₁ l + Y₂ l) ℓ = C.width b Y₁ ℓ + ∑ l ∈ T_s, Y₂ l
  | _, _, _, .leaf l hw hi M => by
      rw [circuitWidth_leaf, circuitWidth_leaf, Finset.sum_singleton]
      ring
  | _, _, _, .gate a he hd left right B => by
      rw [circuitWidth_gate, circuitWidth_gate,
        circuitWidth_const_add_eq b Y₁ Y₂ ℓ left,
        circuitWidth_const_add_eq b Y₁ Y₂ ℓ right,
        Finset.sum_union hd]
      ring

theorem worst_le_of_nonneg {V : Type} [Finite V] (f : V → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ v, f v ≤ c) : Shadow.worst f ≤ c :=
  csSup_le (Set.insert_nonempty _ _) (Set.forall_mem_insert.mpr ⟨hc, Set.forall_mem_range.mpr hf⟩)

theorem worst_nonneg' {V : Type} [Finite V] (f : V → ℝ) : 0 ≤ Shadow.worst f :=
  le_csSup ((Set.finite_range f).insert 0).bddAbove (Set.mem_insert _ _)

theorem multCost_nonneg' {K S₁ : Type} [Field K] [Fintype S₁]
    (b : Module.Basis S₁ ℤ (𝓞 K)) : 0 ≤ Shadow.multCost b := by
  dsimp only [Shadow.multCost]
  have he1 : 0 ≤ Shadow.expandCost S₁ := by
    dsimp only [Shadow.expandCost]
    exact Real.log_nonneg (by linarith [show (0 : ℝ) ≤ Nat.card S₁ by positivity])
  have hrt : 0 ≤ Shadow.radius b (Shadow.table b) := Shadow.radius_nonneg b _
  linarith

theorem circuitWidth_nonneg {K P S₁ : Type} [Field K] [NumberField K] [Fintype S₁]
    {n : ℕ} {e : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    (b : Module.Basis S₁ ℤ (𝓞 K)) (Y : P → ℝ) (ℓ : ℝ)
    (hY : ∀ l, 0 ≤ Y l) (hℓ : 0 ≤ ℓ) :
    ∀ {d : ℕ} {T_s : Finset P} {J : Sector} (C : Circuit K P n e weight I d T_s J),
      0 ≤ C.width b Y ℓ
  | _, _, _, .leaf l hw hi M => by
      rw [circuitWidth_leaf]
      exact add_nonneg (hY l) (worst_nonneg' _)
  | _, _, _, .gate a he hd left right B => by
      rw [circuitWidth_gate]
      have il := circuitWidth_nonneg b Y ℓ hY hℓ left
      have ir := circuitWidth_nonneg b Y ℓ hY hℓ right
      have he1 : 0 ≤ Shadow.expandCost (Fin B.m) := by
        dsimp only [Shadow.expandCost]
        exact Real.log_nonneg (by linarith [show (0 : ℝ) ≤ Nat.card (Fin B.m) by positivity])
      have hm := multCost_nonneg' b
      have hw := worst_nonneg' (fun t : Fin n × Fin B.m =>
        Shadow.coeffCost b (B.fst t.1 t.2) + Shadow.coeffCost b (B.snd t.1 t.2))
      have hinc : 0 ≤ Shadow.increment b B := by
        dsimp only [Shadow.increment]
        linarith
      linarith

theorem implant_leaf {K P : Type} [Field K] {n d : ℕ} {e : ℝ} {weight : P → ℝ}
    {I : P → Fin n → Sector} (M : P → MatrixAt K n) [NeZero n] (δ : 𝓞 K)
    {J : Sector} (l : P) (hw : weight l = 1 / (2 : ℝ) ^ d) (hi : ∀ i, I l i = J)
    (M₀ : Fin n → Vec K n) :
    implant M δ (Circuit.leaf (e := e) l hw hi M₀) =
      Circuit.leaf (e := e) l hw hi (Carry.rows (M l)) := rfl

theorem implant_gate {K P : Type} [Field K] {n d : ℕ} {e : ℝ} {weight : P → ℝ}
    {I : P → Fin n → Sector} (M : P → MatrixAt K n) [NeZero n] (δ : 𝓞 K)
    {T U : Finset P} (a : OAI.NumberTheory.Beal.Angle) (he : a.η ≤ e) (hd : Disjoint T U)
    (left : Circuit K P n e weight I (d + 1) T a.left)
    (right : Circuit K P n e weight I (d + 1) U a.right) (B : Bil K n) :
    implant M δ (.gate a he hd left right B) =
      .gate a he hd (implant M δ left) (implant M δ right) (Polynomial.residue n δ) := rfl

theorem gateCount_implant {K P : Type} [Field K] {n : ℕ} [NeZero n] {e : ℝ} {weight : P → ℝ}
    {I : P → Fin n → Sector} (M : P → MatrixAt K n) (δ : 𝓞 K) :
    ∀ {d : ℕ} {T_s : Finset P} {J : Sector} (C : Circuit K P n e weight I d T_s J),
      gateCount (implant M δ C) = gateCount C
  | _, _, _, .leaf l hw hi M₀ => by
      rw [implant_leaf, gateCount_leaf, gateCount_leaf]
  | _, _, _, .gate a he hd left right B => by
      rw [implant_gate, gateCount_gate, gateCount_gate,
        gateCount_implant M δ left, gateCount_implant M δ right]

theorem circuitWidth_implant_le {K P S₁ : Type} [Field K] [NumberField K] [Fintype S₁]
    {n : ℕ} [NeZero n] {e : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    (b : Module.Basis S₁ ℤ (𝓞 K)) (Y : P → ℝ) (ℓ M_init M_inc : ℝ)
    (M : P → MatrixAt K n) (δ : 𝓞 K)
    (hinit : ∀ l, Shadow.initial b (Carry.rows (M l)) ≤ M_init)
    (hinc : Shadow.increment b (Polynomial.residue n δ) ≤ M_inc) :
    ∀ {d : ℕ} {T_s : Finset P} {J : Sector} (C : Circuit K P n e weight I d T_s J),
      (implant M δ C).width b Y ℓ ≤ (∑ l ∈ T_s, Y l) + (T_s.card : ℝ) * M_init +
        (gateCount C : ℝ) * (M_inc + 3 * ℓ)
  | _, _, _, .leaf l hw hi M₀ => by
      rw [implant_leaf, circuitWidth_leaf, gateCount_leaf]
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
        one_mul, Nat.cast_zero, zero_mul, add_zero]
      linarith [hinit l]
  | _, _, _, .gate a he hd left right B => by
      rw [implant_gate, circuitWidth_gate, gateCount_gate]
      simp only [Finset.sum_union hd, Finset.card_union_of_disjoint hd,
        Nat.cast_add, Nat.cast_one]
      have il := circuitWidth_implant_le b Y ℓ M_init M_inc M δ hinit hinc left
      have ir := circuitWidth_implant_le b Y ℓ M_init M_inc M δ hinit hinc right
      linarith

def constFactory (E : Type) [Field E] [NumberField E] (X Z₀ d₀ n_kit : ℕ)
    (hz : Z₀ + 1 = 2 ^ d₀) (η e H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z₀ d₀)) (hηe : η ≤ e)
    (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f) :
    Factory E (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) PUnit.{1} n_kit e (fun _ => H_f) portion
      (fun l _ => partsLeafSectors X Z₀ d₀ η hz hN l) 0 univ (partsJ X Z₀ d₀ η hz hN) where
  b := RingOfIntegers.basis E
  D := fun _ => partsCircuit E X Z₀ d₀ n_kit η e hz hN hηe (fun _ _ => 0)
    { m := 0, fst := fun _ i => Fin.elim0 i, snd := fun _ i => Fin.elim0 i }
  ℓ := ℓ_f
  pos := fun _ => hH
  slack := hℓ

theorem constFactory_gateCount_le (E : Type) [Field E] [NumberField E] (X Z₀ d₀ n_kit : ℕ)
    (hz : Z₀ + 1 = 2 ^ d₀) (η e H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z₀ d₀)) (hηe : η ≤ e)
    (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f) :
    gateCount ((constFactory E X Z₀ d₀ n_kit hz η e H_f ℓ_f hN hηe hH hℓ).D PUnit.unit) ≤
      Fintype.card (Parts X Z₀) := by
  have hg := gateCount_le_card
    ((constFactory E X Z₀ d₀ n_kit hz η e H_f ℓ_f hN hηe hH hℓ).D PUnit.unit)
  simpa only [Finset.card_univ] using Nat.le_of_succ_le hg

theorem constFactory_depth_le (E : Type) [Field E] [NumberField E] (X Z₀ d₀ n_kit : ℕ)
    (hz : Z₀ + 1 = 2 ^ d₀) (η e H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z₀ d₀)) (hηe : η ≤ e)
    (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f) :
    circuitMaxDepth ((constFactory E X Z₀ d₀ n_kit hz η e H_f ℓ_f hN hηe hH hℓ).D PUnit.unit) ≤
      partsDepthBound X Z₀ :=
  circuitMaxDepth_le_partsDepthBound _

theorem cirFallSum_le_aux {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) (t ω_cap η_cap : ℝ) (hω : 0 ≤ ω_cap) (hη : 0 ≤ η_cap)
    (ht : 0 ≤ t)
    {e : ℝ} {d : ℕ} {I : Leaves J₀ Z → Fin n → Sector}
    {T_s : Finset (Leaves J₀ Z)} {J : Sector}
    (C : Circuit K (Leaves J₀ Z) n e portion I d T_s J)
    (ha : ∀ (a : OAI.NumberTheory.Beal.Angle), a.η ≤ η_cap → a.ω ≤ ω_cap)
    (he : e ≤ η_cap) :
    cirFallSum r a₀ b₀ i t C ≤
      (gateCount C : ℝ) *
        (levelTop t (circuitMaxDepth C) * ω_cap *
          Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) *
            (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ) * (10 * η_cap) +
              Real.sqrt (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ)))) := by
  have hlog : 0 ≤ Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) := by
    have _ := Local.finite (r.ctx.v i)
    rw [Local.card]
    have hp : (1 : ℝ) ≤ ((r.ctx.v i).resPrime.val ^ (r.ctx.v i).f : ℕ) := by
      exact_mod_cast one_le_pow₀ (r.ctx.v i).resPrime.property.pos
    exact Real.log_nonneg hp
  induction C with
  | leaf =>
      rw [cirFallSum]
      simp [gateCount]
  | gate a hae hd left right B ihl ihr =>
      rename_i d_g T_L U_L
      rw [cirFallSum]
      have hspec := cirArity_spec r a₀ b₀ i left
      have har_le : (cirArity r a₀ b₀ i left : ℝ) ≤ (poolKit_fullExtent r a₀ b₀ i : ℝ) := by
        have hpos : (1 : ℕ) ≤ 2 ^ (d_g + 1) := Nat.one_le_pow _ 2 (by omega)
        exact_mod_cast (le_mul_of_one_le_left (Nat.zero_le _) hpos).trans hspec.le
      have hωa : a.ω ≤ ω_cap := ha a (hae.trans he)
      have hηa : a.η ≤ η_cap := hae.trans he
      have hω_nn : 0 ≤ a.ω := by rw [a.omega_eq]; positivity
      have hsqrt : Real.sqrt (2 * (cirArity r a₀ b₀ i left : ℝ)) ≤
          Real.sqrt (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith)
      have hdepth_L : circuitMaxDepth left ≤ circuitMaxDepth (Circuit.gate a hae hd left right B) := by
        simp [circuitMaxDepth]
      have hdepth_R : circuitMaxDepth right ≤ circuitMaxDepth (Circuit.gate a hae hd left right B) := by
        simp [circuitMaxDepth]
      have hd_g : d_g ≤ circuitMaxDepth (Circuit.gate a hae hd left right B) := by
        have hl := leaf_le_circuitMaxDepth left
        simp only [circuitMaxDepth]
        omega
      have hlt_mono : ∀ {D₁ D₂ : ℕ}, D₁ ≤ D₂ → levelTop t D₁ ≤ levelTop t D₂ := fun h12 => by
        unfold levelTop
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h12) ht
      have hlt_L := hlt_mono hdepth_L
      have hlt_R := hlt_mono hdepth_R
      have hlt_g := hlt_mono hd_g
      have hfall_le :
          fall a (cirArity r a₀ b₀ i left) (Local.FieldAt (r.ctx.v i)) (levelTop t d_g) ≤
            levelTop t (circuitMaxDepth (Circuit.gate a hae hd left right B)) * ω_cap *
              Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) *
                (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ) * (10 * η_cap) +
                  Real.sqrt (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ))) := by
        rw [fall]
        have hfac1 : levelTop t d_g * a.ω * Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) ≤
            levelTop t (circuitMaxDepth (Circuit.gate a hae hd left right B)) * ω_cap *
              Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) := by
          refine mul_le_mul_of_nonneg_right ?_ hlog
          exact mul_le_mul hlt_g hωa hω_nn (by unfold levelTop; positivity)
        have hfac2 : 2 * (cirArity r a₀ b₀ i left : ℝ) * (10 * a.η) +
              Real.sqrt (2 * (cirArity r a₀ b₀ i left : ℝ)) ≤
            2 * (poolKit_fullExtent r a₀ b₀ i : ℝ) * (10 * η_cap) +
              Real.sqrt (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ)) := by
          refine add_le_add ?_ hsqrt
          exact mul_le_mul (by linarith) (by linarith) (by linarith [a.pos]) (by positivity)
        have hnn2 : 0 ≤ 2 * (cirArity r a₀ b₀ i left : ℝ) * (10 * a.η) +
            Real.sqrt (2 * (cirArity r a₀ b₀ i left : ℝ)) := by
          have := a.pos; positivity
        exact mul_le_mul hfac1 hfac2 hnn2 (by unfold levelTop; positivity)
      have ihl' : cirFallSum r a₀ b₀ i t left ≤
          (gateCount left : ℝ) * (levelTop t (circuitMaxDepth (Circuit.gate a hae hd left right B)) * ω_cap *
            Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) *
              (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ) * (10 * η_cap) +
                Real.sqrt (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ)))) := by
        refine ihl.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt_L hω) hlog) (by positivity)
      have ihr' : cirFallSum r a₀ b₀ i t right ≤
          (gateCount right : ℝ) * (levelTop t (circuitMaxDepth (Circuit.gate a hae hd left right B)) * ω_cap *
            Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) *
              (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ) * (10 * η_cap) +
                Real.sqrt (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ)))) := by
        refine ihr.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt_R hω) hlog) (by positivity)
      have hgc : (gateCount (Circuit.gate a hae hd left right B) : ℝ) =
          (gateCount left : ℝ) + (gateCount right : ℝ) + 1 := by
        rw [gateCount_gate]; push_cast; ring
      rw [hgc]
      linarith [hfall_le, ihl', ihr']

theorem cirFallSum_constFactory_le {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X Z₀ d₀ n_kit d_kit : ℕ} {C_kit ε_kit : ℝ}
    (r : Pool.Kit T_kit v_kit (Bool × Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T_kit) (t : ℝ) (ht : 0 ≤ t)
    (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f) :
    let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    let J := partsJ X Z₀ d₀ η hz hN
    let E_max := ((n_kit + 1) * (1 + ∑ t_i : ↥T_kit, Carry.multiplicity T_kit t_i.val) *
      Pool.denom (Bool × Cell X) Z₀ * (a₀ + b₀ + d_kit) : ℝ)
    cirFallSum r a₀ b₀ i t (F₀.D PUnit.unit) ≤
      J.mass * ((Fintype.card (Parts X Z₀) : ℝ) * levelTop t (partsDepthBound X Z₀) *
        kitFieldCardBound T_kit v_kit * (2 * E_max * (10 * η) + Real.sqrt (2 * E_max))) := by
  intro F₀ J E_max
  have hω_pos : 0 ≤ J.mass := by
    dsimp only [J]
    rw [partsJ_mass]
    positivity
  have hη_nn : 0 ≤ η := hN.pos.le
  have haux := cirFallSum_le_aux r a₀ b₀ i t J.mass η hω_pos hη_nn ht (F₀.D PUnit.unit)
    (fun a hae => by
      rw [a.omega_eq]
      dsimp only [J]
      rw [partsJ_mass]
      gcongr
      exact a.pos.le)
    le_rfl
  have hgc : (gateCount (F₀.D PUnit.unit) : ℝ) ≤ (Fintype.card (Parts X Z₀) : ℝ) := by
    exact_mod_cast constFactory_gateCount_le E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
  have hdp : levelTop t (circuitMaxDepth (F₀.D PUnit.unit)) ≤ levelTop t (partsDepthBound X Z₀) := by
    unfold levelTop
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (constFactory_depth_le E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ)) ht
  have hfd := kitFieldCardBound_spec r i
  have hfd_nn : 0 ≤ kitFieldCardBound T_kit v_kit := kitFieldCardBound_nonneg T_kit v_kit
  have hext : (poolKit_fullExtent r a₀ b₀ i : ℝ) ≤ E_max := by
    dsimp only [E_max]
    exact_mod_cast poolKit_fullExtent_le r a₀ b₀ i
  have hsqrt : Real.sqrt (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ)) ≤ Real.sqrt (2 * E_max) :=
    Real.sqrt_le_sqrt (by linarith)
  have hfield_nn : 0 ≤ Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) := by
    have _ := Local.finite (r.ctx.v i)
    rw [Local.card]
    have hp : (1 : ℝ) ≤ ((r.ctx.v i).resPrime.val ^ (r.ctx.v i).f : ℕ) := by
      exact_mod_cast one_le_pow₀ (r.ctx.v i).resPrime.property.pos
    exact Real.log_nonneg hp
  have hlt_nn : 0 ≤ levelTop t (circuitMaxDepth (F₀.D PUnit.unit)) := by unfold levelTop; positivity
  have hterm1 : levelTop t (circuitMaxDepth (F₀.D PUnit.unit)) * J.mass *
        Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) ≤
      levelTop t (partsDepthBound X Z₀) * J.mass * kitFieldCardBound T_kit v_kit := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right hdp hω_pos) hfd hfield_nn (by unfold levelTop; positivity)
  have hterm2 : 2 * (poolKit_fullExtent r a₀ b₀ i : ℝ) * (10 * η) +
        Real.sqrt (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ)) ≤
      2 * E_max * (10 * η) + Real.sqrt (2 * E_max) := by
    refine add_le_add ?_ hsqrt
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hext (by norm_num)) (by positivity)
  have hinner : levelTop t (circuitMaxDepth (F₀.D PUnit.unit)) * J.mass *
        Real.log (Nat.card (Local.FieldAt (r.ctx.v i))) *
        (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ) * (10 * η) +
          Real.sqrt (2 * (poolKit_fullExtent r a₀ b₀ i : ℝ))) ≤
      levelTop t (partsDepthBound X Z₀) * J.mass * kitFieldCardBound T_kit v_kit *
        (2 * E_max * (10 * η) + Real.sqrt (2 * E_max)) :=
    mul_le_mul hterm1 hterm2 (by positivity) (by unfold levelTop; positivity)
  refine haux.trans ?_
  calc (gateCount (F₀.D PUnit.unit) : ℝ) * _
      ≤ (Fintype.card (Parts X Z₀) : ℝ) *
          (levelTop t (partsDepthBound X Z₀) * J.mass * kitFieldCardBound T_kit v_kit *
            (2 * E_max * (10 * η) + Real.sqrt (2 * E_max))) :=
        mul_le_mul hgc hinner (by positivity) (Nat.cast_nonneg _)
    _ = J.mass * ((Fintype.card (Parts X Z₀) : ℝ) * levelTop t (partsDepthBound X Z₀) *
          kitFieldCardBound T_kit v_kit * (2 * E_max * (10 * η) + Real.sqrt (2 * E_max))) := by ring

theorem radius_le_of_norm {K X S₁ : Type} [Field K] [NumberField K] {n : ℕ} [Finite X] [Fintype S₁]
    (b : Module.Basis S₁ ℤ (𝓞 K)) (f : X → Vec K n) {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ (x : X) (i : Fin n) (τ : K →+* ℂ), ‖τ ((f x i : 𝓞 K) : K)‖ ≤ M) :
    let C_b := (exists_basis_arch_const b).choose
    Shadow.radius b f ≤ Real.log (max 1 (C_b * M)) := by
  intro C_b
  have hCb_ge : 1 ≤ C_b := (exists_basis_arch_const b).choose_spec.1
  have hCb := (exists_basis_arch_const b).choose_spec.2
  have hpos : 1 ≤ max 1 (C_b * M) := le_max_left _ _
  have hR_nn : 0 ≤ Real.log (max 1 (C_b * M)) := Real.log_nonneg hpos
  refine Shadow.radius_le b f hR_nn fun x i j => ?_
  calc |(b.equivFun (f x i) j : ℝ)| ≤ C_b * M := hCb (f x i) M (hf x i) j
    _ ≤ max 1 (C_b * M) := le_max_right _ _
    _ = Real.exp (Real.log (max 1 (C_b * M))) := (Real.exp_log (lt_of_lt_of_le zero_lt_one hpos)).symm

theorem expandCost_fin_le (m : ℕ) : Shadow.expandCost (Fin m) ≤ Real.log ((m : ℝ) + 1) := by
  simp only [Shadow.expandCost, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact le_rfl

private theorem nat_lt_two_cases (q : ℕ) (hq : q < 2) : q = 0 ∨ q = 1 := by omega

theorem multiLeafFleet_err_crushed {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {T_kit : Finset (FinPlace E)} {v_kit : FinPlace E}
    {X Z₀ d₀ n_kit d_kit : ℕ} [NeZero n_kit] {C_kit ε_kit : ℝ}
    (r : Pool.Kit T_kit v_kit (Bool × Cell X) Z₀ n_kit d_kit C_kit ε_kit)
    (hC_nn : 0 ≤ C_kit)
    (a₀ b₀ : ℕ) (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f) :
    let F₀ := constFactory E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    let C_b := (exists_basis_arch_const F₀.b).choose
    let W₀ := Real.log (C_b * max 1 C_kit)
    let B_arch := ∑ τ : E →+* ℂ, ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 E),
      ‖τ ((RingOfIntegers.basis E i : 𝓞 E) : E)‖
    let W_mat := Real.log (max 1 (C_b * (1 + (v_kit.resPrime.val : ℝ) * C_kit)))
    let W_δ := Real.log (max 1 (C_b * max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2)))
    let A_q := Pool.amount v_kit T_kit n_kit (Pool.denom (Bool × Cell X) Z₀ * d_kit)
      (Pool.denom (Bool × Cell X) Z₀ * a₀) (Pool.denom (Bool × Cell X) Z₀ * b₀)
    let M_init := W_mat + Shadow.multCost F₀.b + Real.log ((n_kit : ℝ) + 1)
    let M_inc := Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) + Shadow.multCost F₀.b +
      2 * (W_δ + Shadow.multCost F₀.b + Real.log ((n_kit : ℝ) + 1))
    let W_tot := (Fintype.card (Parts X Z₀) : ℝ) * (W₀ + M_init) + A_q +
      (Fintype.card (Parts X Z₀) : ℝ) * (M_inc + 3 * ℓ_f)
    (multiLeafFleet r F₀ a₀ b₀).work.err ≤
      (Fintype.card (Parts X Z₀) : ℝ) *
        Shadow.rate (Nat.card (Fin n_kit × Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ)
          (levelTop H_f (Fintype.card (Parts X Z₀))) W_tot ℓ_f := by
  intro F₀ C_b W₀ B_arch W_mat W_δ A_q M_init M_inc W_tot
  have _ := multiLeafInput_finite r a₀ b₀
  have _ := multiLeafInput_nonempty r a₀ b₀
  have hallow := multiLeafFleet_err_le r F₀ a₀ b₀
  have hCb_ge : 1 ≤ C_b := (exists_basis_arch_const F₀.b).choose_spec.1
  have hCb := (exists_basis_arch_const F₀.b).choose_spec.2
  have hmult_nn : 0 ≤ Shadow.multCost F₀.b := multCost_nonneg' F₀.b
  have hWmat_nn : 0 ≤ W_mat := Real.log_nonneg (le_max_left _ _)
  have hWδ_nn : 0 ≤ W_δ := Real.log_nonneg (le_max_left _ _)
  have hlogn_nn : 0 ≤ Real.log ((n_kit : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n_kit by positivity])
  have hlogn2_nn : 0 ≤ Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n_kit * n_kit : ℕ) by positivity])
  have hMinit_nn : 0 ≤ M_init := by dsimp only [M_init]; linarith
  have hMinc_nn : 0 ≤ M_inc := by dsimp only [M_inc]; linarith
  have hmat_bound : ∀ l (i j : Fin n_kit) (τ : E →+* ℂ),
      ‖τ (Carry.rows (r.matrix l) i j : E)‖ ≤ 1 + (v_kit.resPrime.val : ℝ) * C_kit := by
    intro l i j τ
    dsimp only [Carry.rows, Pool.Kit.matrix, Carry.Shear.lin, LinearMap.coe_mk, AddHom.coe_mk,
      Carry.Shear.apply, Carry.Shear.project]
    have hlin := (r.top l).lin_bound
    have hPi_norm : ∀ k : Fin n_kit,
        ‖τ (((Pi.single (M := fun _ : Fin n_kit => 𝓞 E) j 1 k) : 𝓞 E) : E)‖ ≤ 1 := fun k => by
      by_cases hk : k = j
      · subst hk; simp only [Pi.single_eq_same, map_one, norm_one, le_rfl]
      · simp only [Pi.single_eq_of_ne hk, map_zero, norm_zero, zero_le_one]
    split_ifs with hi
    · simp only [map_add, map_sum]
      refine (norm_add_le _ _).trans (add_le_add (hPi_norm _) ?_)
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k : Fin n_kit,
          ‖τ ((if Pool.count l * d_kit ≤ k.val then
              (r.top l).U ⟨i.val, hi⟩ k * Pi.single (M := fun _ : Fin n_kit => 𝓞 E) j 1 k else 0 : 𝓞 E) : E)‖ ≤
            if k = j then (v_kit.resPrime.val : ℝ) * C_kit else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte]
          split_ifs
          · rw [Pi.single_eq_same, mul_one]
            exact hlin ⟨i.val, hi⟩ k τ
          · simp [mul_nonneg (Nat.cast_nonneg _) hC_nn]
        · have h0 : (if Pool.count l * d_kit ≤ k.val then
              (r.top l).U ⟨i.val, hi⟩ k * Pi.single (M := fun _ : Fin n_kit => 𝓞 E) j 1 k else 0 : 𝓞 E) = 0 := by
            simp [Pi.single_eq_of_ne hkj]
          simp only [h0, hkj, ↓reduceIte, map_zero, norm_zero, le_refl]
      refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
      simp [Finset.sum_ite_eq']
    · exact (hPi_norm i).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hC_nn))
  have hBarch_nn : 0 ≤ B_arch := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hδ_arch : ∀ (τ : E →+* ℂ), ‖τ (r.ctx.δ : E)‖ ≤
      B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2 := by
    intro τ
    let b_std := RingOfIntegers.basis E
    have hsum : r.ctx.δ = ∑ i, (b_std.equivFun r.ctx.δ i : ℤ) • b_std i := Shadow.reconstruct b_std r.ctx.δ
    have hxK : (r.ctx.δ : E) = ∑ i, ((b_std.equivFun r.ctx.δ i : ℤ) : E) * ((b_std i : 𝓞 E) : E) := by
      conv_lhs => rw [hsum]
      simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast]
    have hshort := r.short
    have hnorm1 : ‖τ (r.ctx.δ : E)‖ ≤
        (∑ i, ‖τ ((b_std i : 𝓞 E) : E)‖) *
          Real.exp (Real.log ((v_kit.resPrime.val * Carry.support T_kit) ^ 2 : ℕ)) := by
      rw [hxK, map_sum]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, mul_comm]
      exact mul_le_mul_of_nonneg_left (hshort i) (norm_nonneg _)
    have hexp_pos : (0 : ℕ) < (v_kit.resPrime.val * Carry.support T_kit) ^ 2 :=
      pow_pos (Nat.mul_pos v_kit.resPrime.property.pos (Carry.support_pos T_kit)) 2
    have hexp_eq : Real.exp (Real.log (((v_kit.resPrime.val * Carry.support T_kit) ^ 2 : ℕ) : ℝ)) =
        ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2 := by
      rw [Real.exp_log (by exact_mod_cast hexp_pos)]
      push_cast
      ring
    rw [hexp_eq] at hnorm1
    have hBτ : (∑ i, ‖τ ((b_std i : 𝓞 E) : E)‖) ≤ B_arch :=
      Finset.single_le_sum (f := fun τ' : E →+* ℂ => ∑ i, ‖τ' ((b_std i : 𝓞 E) : E)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ τ)
    exact hnorm1.trans (mul_le_mul_of_nonneg_right hBτ (sq_nonneg _))
  have hinit_le : ∀ l (i : Fin n_kit),
      Shadow.coeffCost F₀.b (Carry.rows (r.matrix l) i) ≤ M_init := by
    intro l i
    rw [Shadow.coeffCost]
    have hrad := radius_le_of_norm F₀.b (fun (_ : PUnit) => Carry.rows (r.matrix l) i)
      (by positivity) (fun _ j τ => hmat_bound l i j τ)
    have hexp := expandCost_fin_le n_kit
    dsimp only [M_init, W_mat]
    linarith
  have hinit_worst : ∀ l, Shadow.initial F₀.b (Carry.rows (r.matrix l)) ≤ M_init := fun l => by
    rw [Shadow.initial]
    exact worst_le_of_nonneg _ hMinit_nn fun i => hinit_le l i
  have hM_δ_nn : 0 ≤ max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2) :=
    le_trans zero_le_one (le_max_left _ _)
  have hres_inc : Shadow.increment F₀.b (Polynomial.residue n_kit r.ctx.δ) ≤ M_inc := by
    rw [Shadow.increment]
    have hexp1 : Shadow.expandCost (Fin (Polynomial.residue n_kit r.ctx.δ).m) ≤
        Real.log (((n_kit * n_kit : ℕ) : ℝ) + 1) := by
      dsimp only [Polynomial.residue, Shadow.expandCost]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      exact le_rfl
    have hfst : ∀ (i : Fin n_kit) (u : Fin (n_kit * n_kit)),
        Shadow.coeffCost F₀.b ((Polynomial.residue n_kit r.ctx.δ).fst i u) ≤
          W_δ + Shadow.multCost F₀.b + Real.log ((n_kit : ℝ) + 1) := by
      intro i u
      rw [Shadow.coeffCost]
      have hnorm : ∀ (_ : PUnit) (j : Fin n_kit) (τ : E →+* ℂ),
          ‖τ (((Polynomial.residue n_kit r.ctx.δ).fst i u j : 𝓞 E) : E)‖ ≤
            max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2) := by
        intro _ j τ
        dsimp only [Polynomial.residue, Polynomial.pick]
        by_cases hj : j = (Polynomial.spread n_kit u).1
        · subst hj
          rw [Pi.single_eq_same]
          split_ifs
          · have hlt : ((Polynomial.spread n_kit u).1.val + (Polynomial.spread n_kit u).2.val) < 2 * n_kit := by
              have h1 := (Polynomial.spread n_kit u).1.isLt
              have h2 := (Polynomial.spread n_kit u).2.isLt
              omega
            have hdiv : ((Polynomial.spread n_kit u).1.val + (Polynomial.spread n_kit u).2.val) / n_kit < 2 :=
              Nat.div_lt_iff_lt_mul (NeZero.pos n_kit) |>.mpr hlt
            have hcase : ((Polynomial.spread n_kit u).1.val + (Polynomial.spread n_kit u).2.val) / n_kit = 0 ∨
                ((Polynomial.spread n_kit u).1.val + (Polynomial.spread n_kit u).2.val) / n_kit = 1 :=
              nat_lt_two_cases _ hdiv
            rcases hcase with hc0 | hc1
            · rw [hc0, pow_zero]
              simp only [map_one, norm_one]
              exact le_max_left _ _
            · rw [hc1, pow_one]; exact (hδ_arch τ).trans (le_max_right _ _)
          · simp only [map_zero, norm_zero]; exact hM_δ_nn
        · rw [Pi.single_eq_of_ne hj]
          simp only [map_zero, norm_zero]; exact hM_δ_nn
      have hrad := radius_le_of_norm F₀.b (fun (_ : PUnit) => (Polynomial.residue n_kit r.ctx.δ).fst i u)
        hM_δ_nn hnorm
      have hexp := expandCost_fin_le n_kit
      dsimp only [W_δ]
      linarith
    have hsnd : ∀ (i : Fin n_kit) (u : Fin (n_kit * n_kit)),
        Shadow.coeffCost F₀.b ((Polynomial.residue n_kit r.ctx.δ).snd i u) ≤
          W_δ + Shadow.multCost F₀.b + Real.log ((n_kit : ℝ) + 1) := by
      intro i u
      rw [Shadow.coeffCost]
      have hnorm : ∀ (_ : PUnit) (j : Fin n_kit) (τ : E →+* ℂ),
          ‖τ (((Polynomial.residue n_kit r.ctx.δ).snd i u j : 𝓞 E) : E)‖ ≤
            max 1 (B_arch * ((v_kit.resPrime.val * Carry.support T_kit : ℕ) : ℝ) ^ 2) := by
        intro _ j τ
        dsimp only [Polynomial.residue, Polynomial.pick]
        by_cases hj : j = (Polynomial.spread n_kit u).2
        · subst hj
          rw [Pi.single_eq_same]
          simp only [map_one, norm_one]
          exact le_max_left _ _
        · rw [Pi.single_eq_of_ne hj]
          simp only [map_zero, norm_zero]; exact hM_δ_nn
      have hrad := radius_le_of_norm F₀.b (fun (_ : PUnit) => (Polynomial.residue n_kit r.ctx.δ).snd i u)
        hM_δ_nn hnorm
      have hexp := expandCost_fin_le n_kit
      dsimp only [W_δ]
      linarith
    have hworst := worst_le_of_nonneg
      (fun t : Fin n_kit × Fin (Polynomial.residue n_kit r.ctx.δ).m =>
        Shadow.coeffCost F₀.b ((Polynomial.residue n_kit r.ctx.δ).fst t.1 t.2) +
          Shadow.coeffCost F₀.b ((Polynomial.residue n_kit r.ctx.δ).snd t.1 t.2))
      (by linarith) (fun t => add_le_add (hfst t.1 t.2) (hsnd t.1 t.2))
    dsimp only [M_inc]
    linarith
  have hAq_nn : 0 ≤ A_q := by
    dsimp only [A_q, Pool.amount, Shear.unitWidth]
    exact add_nonneg (Real.log_natCast_nonneg _)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _))
  have hW0_nn : 0 ≤ W₀ := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hCb_ge (le_max_left _ _))
  have hraw_rad : ∀ l : Parts X Z₀,
      Shadow.radius F₀.b (multiLeafRaw r a₀ b₀ PUnit.unit l) ≤ W₀ + portion l * A_q := by
    intro l
    have hCW : 1 ≤ C_b * max 1 C_kit := one_le_mul_of_one_le_of_one_le hCb_ge (le_max_left _ _)
    have hYq_nn : 0 ≤ W₀ + portion l * A_q :=
      add_nonneg hW0_nn (mul_nonneg (portion_pos l).le hAq_nn)
    refine Shadow.radius_le F₀.b _ hYq_nn fun u i s => ?_
    have harch := r.signal_arch l a₀ b₀ (u l) i
    calc |(F₀.b.equivFun (multiLeafRaw r a₀ b₀ PUnit.unit l u i) s : ℝ)|
        ≤ C_b * (C_kit * Real.exp (portion l * A_q)) := hCb _ _ (harch) s
      _ ≤ C_b * (max 1 C_kit * Real.exp (portion l * A_q)) := by
          gcongr
          exact le_max_right _ _
      _ = (C_b * max 1 C_kit) * Real.exp (portion l * A_q) := by ring
      _ = Real.exp (W₀ + portion l * A_q) := by
          rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le hCW)]
  let F_q := multiLeafFactory r F₀
  have hsize_le : F_q.size (multiLeafRaw r a₀ b₀) PUnit.unit ≤ W_tot := by
    change Circuit.width F₀.b (fun l => Shadow.radius F₀.b (multiLeafRaw r a₀ b₀ PUnit.unit l)) ℓ_f
        (implant r.matrix r.ctx.δ (F₀.D PUnit.unit)) ≤ W_tot
    have hw_mono := circuitWidth_mono F₀.b
      (fun l => Shadow.radius F₀.b (multiLeafRaw r a₀ b₀ PUnit.unit l))
      (fun l => W₀ + portion l * A_q) ℓ_f ℓ_f hraw_rad le_rfl (implant r.matrix r.ctx.δ (F₀.D PUnit.unit))
    have hcw := circuitWidth_implant_le F₀.b (fun l => W₀ + portion l * A_q) ℓ_f M_init M_inc
      r.matrix r.ctx.δ hinit_worst hres_inc (F₀.D PUnit.unit)
    have hsum_Y : (∑ l : Parts X Z₀, (W₀ + portion l * A_q)) =
        (Fintype.card (Parts X Z₀) : ℝ) * W₀ + A_q := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, Erdos137.Up.portions (Bool × Cell X) Z₀, one_mul]
    have hgc_le : (gateCount (F₀.D PUnit.unit) : ℝ) ≤ (Fintype.card (Parts X Z₀) : ℝ) := by
      exact_mod_cast constFactory_gateCount_le E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
    have hinc_nn : 0 ≤ M_inc + 3 * ℓ_f := by linarith
    refine hw_mono.trans (hcw.trans ?_)
    simp only [Finset.card_univ]
    rw [hsum_Y]
    calc (Fintype.card (Parts X Z₀) : ℝ) * W₀ + A_q +
          (Fintype.card (Parts X Z₀) : ℝ) * M_init +
          (gateCount (F₀.D PUnit.unit) : ℝ) * (M_inc + 3 * ℓ_f)
        ≤ (Fintype.card (Parts X Z₀) : ℝ) * W₀ + A_q +
            (Fintype.card (Parts X Z₀) : ℝ) * M_init +
            (Fintype.card (Parts X Z₀) : ℝ) * (M_inc + 3 * ℓ_f) := by gcongr
      _ = W_tot := by dsimp only [W_tot]; ring
  have hgc_imp : (gateCount (F_q.D PUnit.unit) : ℝ) ≤ (Fintype.card (Parts X Z₀) : ℝ) := by
    change (gateCount (implant r.matrix r.ctx.δ (F₀.D PUnit.unit)) : ℝ) ≤ _
    rw [gateCount_implant]
    exact_mod_cast constFactory_gateCount_le E X Z₀ d₀ n_kit hz η η H_f ℓ_f hN le_rfl hH hℓ
  have hw_nn : 0 ≤ F_q.size (multiLeafRaw r a₀ b₀) PUnit.unit := by
    dsimp only [Factory.size]
    exact circuitWidth_nonneg F_q.b _ F_q.ℓ (fun _ => Shadow.radius_nonneg _ _) hℓ _
  have hrate_le : Shadow.rate (Nat.card (Fin n_kit × Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ)
        (levelTop H_f (0 + (Finset.univ : Finset (Parts X Z₀)).card))
        (F_q.size (multiLeafRaw r a₀ b₀) PUnit.unit) ℓ_f ≤
      Shadow.rate (Nat.card (Fin n_kit × Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ)
        (levelTop H_f (Fintype.card (Parts X Z₀))) W_tot ℓ_f := by
    dsimp only [Shadow.rate]
    rw [zero_add, Finset.card_univ]
    have hlt_nn : 0 ≤ levelTop H_f (Fintype.card (Parts X Z₀)) := by unfold levelTop; positivity
    gcongr
  refine hallow.trans ?_
  change (∑ _q : PUnit.{1}, (gateCount (F_q.D PUnit.unit) : ℝ) *
      Shadow.rate (Nat.card (Fin n_kit × Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ)
        (levelTop H_f (0 + (Finset.univ : Finset (Parts X Z₀)).card))
        (F_q.size (multiLeafRaw r a₀ b₀) PUnit.unit) ℓ_f) ≤ _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, nsmul_eq_mul, Nat.cast_one, one_mul]
  refine mul_le_mul hgc_imp hrate_le ?_ (Nat.cast_nonneg _)
  dsimp only [Shadow.rate]
  have hlt_nn : 0 ≤ levelTop H_f (0 + (Finset.univ : Finset (Parts X Z₀)).card) := by
    unfold levelTop; positivity
  positivity

theorem output_quote_constFactory_le {E : Type} [Field E] [NumberField E]
    (X Z₀ d₀ n_kit : ℕ) (hz : Z₀ + 1 = 2 ^ d₀) (η H_f ℓ_f : ℝ)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z₀ d₀)) (hH : 0 ≤ H_f) (hℓ : 0 ≤ ℓ_f)
    {Q : Type} [Fintype Q]
    (F : Factory E (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) Q n_kit η (fun _ => H_f) portion
      (fun l _ => partsLeafSectors X Z₀ d₀ η hz hN l) 0 univ (partsJ X Z₀ d₀ η hz hN))
    (hFℓ : F.ℓ = ℓ_f)
    (hF_gc : ∀ q : Q, gateCount (F.D q) ≤ Fintype.card (Parts X Z₀))
    (hF_w : ∀ (q : Q) (W : ℝ), 0 ≤ W →
      (F.D q).width F.b (fun _ => W) F.ℓ ≤
        (Fintype.card (Parts X Z₀) : ℝ) * (W + Shadow.multCost F.b + Real.log ((n_kit : ℝ) + 1)) +
        (Fintype.card (Parts X Z₀) : ℝ) * (Shadow.multCost F.b + 3 * ℓ_f))
    (B W L t δ : ℝ) (k_len : ℕ) (hW : 0 ≤ W) (_hL : 0 ≤ L) (_ht : 0 ≤ t) (_hδ : 0 ≤ δ) :
    let ω := (partsJ X Z₀ d₀ η hz hN).mass
    let W_q := (Fintype.card (Parts X Z₀) : ℝ) * (W + Shadow.multCost F.b + Real.log ((n_kit : ℝ) + 1)) +
      (Fintype.card (Parts X Z₀) : ℝ) * (Shadow.multCost F.b + 3 * ℓ_f)
    Output.quote F B W L ω t δ k_len ≤
      (k_len : ℝ) * ((Fintype.card (Parts X Z₀) : ℝ) *
        levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) *
        (2 * W_q + 48) * Real.exp (-ℓ_f / 4) / ω +
        δ * L * Output.multiplier F B W) + L * (3 * δ * t) := by
  intro ω W_q
  unfold Output.quote
  have hmn : 0 ≤ Shadow.multCost F.b := multCost_nonneg' F.b
  have hW_nn : 0 ≤ W_q := by
    dsimp only [W_q]
    have : 0 ≤ Real.log ((n_kit : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n_kit by positivity])
    positivity
  have hlt_nn : 0 ≤ levelTop H_f (Fintype.card (Parts X Z₀)) := by unfold levelTop; positivity
  have hcomp : Output.complexity F W ≤
      (Fintype.card (Parts X Z₀) : ℝ) * levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) * (2 * W_q + 48) := by
    unfold Output.complexity
    have hnn : 0 ≤ (Fintype.card (Parts X Z₀) : ℝ) * levelTop H_f (Fintype.card (Parts X Z₀)) *
        (Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : ℝ) * (2 * W_q + 48) := by positivity
    refine worst_le_of_nonneg _ hnn fun q => ?_
    have hgc : (gateCount (F.D q) : ℝ) ≤ (Fintype.card (Parts X Z₀) : ℝ) := by
      exact_mod_cast hF_gc q
    have hwidth := hF_w q W hW
    have hw_nn : 0 ≤ (F.D q).width F.b (fun _ => W) F.ℓ :=
      circuitWidth_nonneg F.b _ F.ℓ (fun _ => hW) F.slack _
    have hlt_eq : levelTop H_f (0 + (Finset.univ : Finset (Parts X Z₀)).card) =
        levelTop H_f (Fintype.card (Parts X Z₀)) := by
      rw [zero_add, Finset.card_univ]
    rw [hlt_eq]
    gcongr
  have hω_pos : 0 < ω := by
    dsimp only [ω]
    rw [partsJ_mass]
    have := hN.pos
    positivity
  rw [hFℓ]
  gcongr

end

end Erdos137.FinalPlanSetup
