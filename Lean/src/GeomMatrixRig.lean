import GeomShared
import GeomMatrixEmp
import OAI.NumberTheory.Beal.PowerPrice.Empirical

/-! The finite-parameter comparison (A-P) in S. An embedding-wise
torus bound suffices. The initial penalty, thermal comparison and
the two shifted cold bounds are kept as explicit input data. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter Topology
open scoped Classical BigOperators
noncomputable section

variable {ν A K X : Type} [Field A] [Field K] [NumberField K] [Fintype X]
  {T : Trial A ν X} {i : K →+* A} {S : Gauss.System i} {w : ν → ℝ} {t q : ℝ}
  [Nonempty X] [Finite ν] [IsTotallyComplex K]
  [CharZero A] [Algebra.IsAlgebraic ℚ A]

omit [IsTotallyComplex K] in
theorem matrix_at_place (v : InfinitePlace K) (D : Coupled T)
    (w₁ r : Option ν → ℝ) (w₂ : ν → ℝ) (M Z : ℝ)
    (C : Body S.cold.lab X) (hsim : C.out.Sim S.cold.lab.int (D.gears.mapCoeff (S.arena.eval w₁)))
    (hr : t • r = w₁ - fill w + q • fill (w₂-w))
    (ha : ∀ σ : A →+* ℂ, σ.comp i = v.embedding →
      ∀ z : Option ν → ℂ, (∀ j, ‖z j‖ = exp (r j)) →
        ∃ b : X → ℝ, (∀ x, 0 ≤ b x + Z) ∧
          (∀ x k, ‖MvPolynomial.eval₂Hom σ z (D.gears.coeff x k)‖ ≤ exp (b x)) ∧
          (𝔼 x, b x) ≤ M) :
    ∃ g : MatrixShift S T w t q v,
      g.D = D ∧ g.C = C ∧ g.w₁ = w₁ ∧ g.w₂ = w₂ ∧ g.M v.embedding = M := by
  let := Fintype.ofFinite D.gears.idx
  obtain ⟨c,hc⟩ := base_arch (fun p : X × D.gears.idx => D.gears.coeff p.1 p.2)
  let ρ (σ : K →+* ℂ) := if σ = v.embedding then r else fun _ => 0
  let N (σ : K →+* ℂ) := if σ = v.embedding then M else max c (-Z)
  have H : D.Arch i ρ N Z := by
    intro σ z hz
    by_cases h : σ.comp i = v.embedding
    · simpa [N,h] using ha σ h z (by simpa [ρ,h] using hz)
    have hz' : ∀ j, ‖z j‖ = exp 0 := by simpa [ρ,h] using hz
    refine ⟨fun _ => max c (-Z), fun _ => by linarith [le_max_right c (-Z)], ?_, by simp [N,h]⟩
    intro x k
    exact (single_le_sum (f:=fun p : X × D.gears.idx =>
      ‖MvPolynomial.eval₂Hom σ z (D.gears.coeff p.1 p.2)‖)
      (fun _ _ => norm_nonneg _) (mem_univ (x,k))).trans ((hc σ z hz').trans (exp_le_exp.mpr (le_max_left _ _)))
  exact ⟨⟨D,w₁,w₂,N,ρ,Z,H,C,hsim,by simpa [ρ] using hr⟩,rfl,rfl,rfl,rfl,by simp [N]⟩

theorem matrix_cascade (hS : Core S) (W : Finset (FinPlace K)) (ht : 0 < t) (hq : 0 ≤ q)
    (g : ∀ v : InfinitePlace K, MatrixShift S T w t q v)
    (C ℓ : ℝ) (N : FinPlace K → ℝ) (B : InfinitePlace K → ℝ)
    (hc : S.coldPrice T w = C-ℓ)
    (hn : ∀ v ∈ W, S.mean v t (fun ω => T.price S.arena (S.lab ω) w) ≤ N v)
    (h₁ : ∀ v, (Coupled.cover S.cold T (g v).C).cost T.env ≤ B v)
    (h₂ : ∀ v, S.coldPrice T (g v).w₂ ≤ C) :
    (∑ v ∈ W, v.place.weight * (C - N v)) ≤
      (𝔼 σ : K →+* ℂ, let v := InfinitePlace.mk σ
        t*((g v).M v.embedding + T.dim) + (B v-C)) +
      (mass W + 1 + q)*ℓ := by
  have : Costs := Cone.costs
  have H := matrix_empirical hS W ht hq g
  have h (v : FinPlace K) (hv : v ∈ W) :
      v.place.weight*(C-N v) ≤
        v.place.weight*S.mean v t (S.loss T w) + v.place.weight*ℓ := by
    unfold Gauss.System.loss
    rw [Mean.sub,Mean.const,hc,← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hn v hv]) v.place.weight_pos.le
  have H' := sum_le_sum h
  rw [sum_add_distrib,← sum_mul] at H'
  refine H'.trans ((add_le_add H le_rfl).trans ?_)
  have e (σ : K →+* ℂ) : (g (InfinitePlace.mk σ)).price 0 ≤
      (let v := InfinitePlace.mk σ
       t*((g v).M v.embedding + T.dim) + (B v-C)) + (1+q)*ℓ := by
    unfold Gauss.System.coldPrice at hc h₂
    simp only [MatrixShift.price,sub_zero,add_zero,one_mul,zero_mul,hc]
    linarith only [h₁ (InfinitePlace.mk σ),mul_le_mul_of_nonneg_left (h₂ (InfinitePlace.mk σ)) hq]
  have hE := expect_le_expect (s:=univ) fun σ _ => e σ
  rw [expect_add_distrib,expect_const univ_nonempty] at hE
  refine (add_le_add hE le_rfl).trans_eq ?_
  unfold mass
  ring


open PowerPrice
variable {I : Type} [Fintype I] {ι : I → Type} [∀ j, Fintype (ι j)]

set_option maxHeartbeats 1000000 in
theorem matrix_rig (hS : Core S) (R : Rig A X ι) (W : Finset (FinPlace K))
    {t q : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
    (w : ∀ j, ι j → ℝ) (f : I → ℕ → ℝ)
    (hf : ∀ j, f j 0 = 0) (hm : ∀ j, Monotone (f j))
    (g : ∀ v : InfinitePlace K, MatrixShift S R.trial (extend X w f) t q v)
    (h₂ : ∀ v, (g v).w₂ = extend X w 0)
    (B : InfinitePlace K → ℝ)
    (h₁ : ∀ v, (Coupled.cover S.cold R.trial (g v).C).cost R.trial.env ≤ B v) :
    R.debit S W t w 0 ≤
      (𝔼 σ : K →+* ℂ, let v := InfinitePlace.mk σ
        t*((g v).M v.embedding + R.trial.dim) + (B v-R.cold S w)) +
      (mass W + 1 + q)*R.drop S w f := by
  have : Costs := Cone.costs
  let N (v : FinPlace K) := S.mean v t (fun ω =>
    R.trial.price S.arena (S.lab ω) (extend X w 0))
  have hi : S.coldPrice R.trial (extend X w f) = R.cold S w - R.drop S w f := by
    rw [Rig.drop,sub_sub_cancel]
  have hh (v) (_ : v ∈ W) :
      S.mean v t (fun ω => R.trial.price S.arena (S.lab ω) (extend X w f)) ≤ N v := by
    refine Mean.mono _ (hS.bounded_price R.trial v t _)
      (hS.bounded_price R.trial v t _) fun ω => ?_
    exact R.price_le (S.generic_lab ω) w hf hm
  have h := matrix_cascade hS W ht hq g (R.cold S w) (R.drop S w f) N B hi hh h₁
    (fun v => by rw [h₂]; exact le_rfl)
  unfold Rig.debit Gauss.System.loss
  simp only [Mean.sub,Mean.const]
  exact h

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.matrix_rig
#print axioms Erdos137.Relative.Newton.matrix_at_place
