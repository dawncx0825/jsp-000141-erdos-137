import GeomCoupled

/- Adapted from OpenAI math d8a83e95, Apache 2.0,
OAI/NumberTheory/Beal/Gauss/BatchArch.lean. The deformed batch
shares its index and empirical type with the original trial. -/
namespace Erdos137.Relative.Newton.Coupled
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone
open scoped BigOperators
noncomputable section

variable {A K ν X : Type} [Field A] [Field K] {T : Trial A ν X}
    {i : K →+* A} {n : ℕ} {s : Finset (Fin n → X)}
    [Fintype X] [Nonempty X]

private theorem dim_card (T : Trial A ν X) [∀ j, Fintype (T.idx j)] [DecidableEq T.S] :
    (Fintype.card (s × (Fin n → ∀ j, T.idx j)) : ℝ) ≤ Real.exp (n * T.dim) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_fin,
    Trial.dim, Real.exp_nat_mul, Real.exp_add, mul_pow, Real.exp_sum]
  simp_rw [Nat.card_eq_fintype_card]
  have h (j) : 0 < (Fintype.card (T.idx j) : ℝ) := by positivity
  rw [Real.exp_log (by positivity)]
  simp_rw [Real.exp_log (h _)]
  have hs : Fintype.card s ≤ Fintype.card X ^ n := by
    simpa using Fintype.card_subtype_le (fun x => x ∈ s)
  exact_mod_cast Nat.mul_le_mul_right _ hs

variable (U : Coupled T)
private theorem batch_bound (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    (σ : A →+* ℂ) (z : Option ν → ℂ) {ε : ℝ} (hs : Trial.Typical s ε)
    (b : X → ℝ) (Z : ℝ) (hZ : ∀ x, 0 ≤ b x + Z) (hb : ∀ x k,
      ‖MvPolynomial.eval₂Hom σ z (U.gears.coeff x k)‖ ≤ Real.exp (b x)) :
    anorm (X:=(T.batchTape R r s).idx) σ z (U.batch R r s).total ≤
      Real.exp (n * T.dim + n * (1+ε) * (𝔼 x, b x) + n * ε * Z) := by
  classical
  let (j : T.S) := Fintype.ofFinite (T.idx j)
  let enc (p : s × (Fin n → ∀ j, T.idx j)) : (T.batchTape R r s).idx :=
    fun j => ((T.listen R r).encode (p.1.val j), p.2 j)
  let D := Finset.univ.image enc
  have outside (a) (_ : a ∈ Finset.univ) (ha : a ∉ D) :
      ‖MvPolynomial.eval₂Hom σ z ((U.batch R r s).total a)‖ = 0 := by
    suffices (U.batch R r s).total a = 0 by rw [this, map_zero, norm_zero]
    by_contra h
    obtain ⟨w,hw,he⟩ := Fam.total_batch_ne (V := T.listen R r) U.gears a h
    exact ha (Finset.mem_image.mpr ⟨(⟨w,hw⟩,fun j => (a j).2),Finset.mem_univ _,
      funext fun j => Prod.ext (he j) rfl⟩)
  erw [anorm, ← Finset.sum_subset (Finset.subset_univ D) outside, add_assoc,Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show (D.card : ℝ) ≤ Real.exp (n*T.dim) from
    le_trans (by exact_mod_cast Finset.card_image_le) (dim_card (s := s) T))
    (Real.exp_pos _).le)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  obtain ⟨⟨⟨w,hw⟩,q⟩,_,rfl⟩ := Finset.mem_image.mp ha
  have e : (U.batch R r s).total (enc (⟨w,hw⟩,q)) = ∏ j, U.gears.coeff (w j) (q j) :=
    Fam.total_batch_encode U.gears (T.listen_sep R r) w hw q
  erw [e, map_prod, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb (w j) (q j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp]
  have hh := hs w hw (fun x => b x + Z) hZ
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have huv : ((∑ x, (b x + Z)) / Nat.card X) = (𝔼 x, b x) + Z := by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ,← Finset.expect_eq_sum_div_card,
      Finset.expect_add_distrib,Fintype.expect_const]
  rw [huv] at hh
  linarith only [hh]

def Arch (i : K →+* A) (ρ : (K →+* ℂ) → Option ν → ℝ)
    (M : (K →+* ℂ) → ℝ) (Z : ℝ) : Prop :=
  ∀ σ : A →+* ℂ, ∀ z : Option ν → ℂ,
    (∀ j, ‖z j‖ = Real.exp (ρ (σ.comp i) j)) →
    ∃ b : X → ℝ, (∀ x, 0 ≤ b x + Z) ∧
      (∀ x k, ‖MvPolynomial.eval₂Hom σ z (U.gears.coeff x k)‖ ≤ Real.exp (b x)) ∧
      (𝔼 x, b x) ≤ M (σ.comp i)

theorem batch_arch (R : Rows X) (r : ℝ) [Fintype (T.batchTape R r s).idx]
    {ρ M Z} (h : U.Arch i ρ M Z) {ε : ℝ} (hε : 0 < ε) (hs : Trial.Typical s ε) :
    PolyArch (X:=(T.batchTape R r s).idx) i (U.batch R r s).total ρ (fun σ => n*((1+ε)*M σ + T.dim + ε*Z)) := by
  intro σ z hz
  obtain ⟨b,hZ,hb,hm⟩ := h σ z hz
  refine (U.batch_bound R r σ z hs b Z hZ hb).trans (Real.exp_le_exp.mpr ?_)
  have hc := mul_le_mul_of_nonneg_left hm (show 0 ≤ n*(1+ε) by positivity)
  linarith only [hc]

end
end Erdos137.Relative.Newton.Coupled
#print axioms Erdos137.Relative.Newton.Coupled.batch_arch
