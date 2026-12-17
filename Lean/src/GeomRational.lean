import OAI.NumberTheory.Beal.Gauss.Core
import OAI.NumberTheory.Beal.Gauss.Power
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-! The constant-tensor comparison with denominators used in P §A5.
If the requested set contains all primes of a common denominator,
clearing it costs zero, including the signs of the local losses. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real
open scoped Classical BigOperators
noncomputable section

variable {K A X : Type} [Field K] [NumberField K] [Field A] [Fintype X]
  {i : K →+* A} {S : Gauss.System i}

theorem denominator_sum {V : Finset (FinPlace K)} {m : ℕ} (hm : m ≠ 0)
    (hv : ∀ v : FinPlace K, v ∉ V → v.abv m = 1) :
    (∑ v ∈ V, v.place.weight * log (v.abv m)) = -log m := by
  have h := Place.product_formula (m:K)
  have hf : Function.HasFiniteSupport
      (fun v : Place K => v.weight * log (v.abv m)) := by
    refine (Place.hasFiniteMulSupport (show (m:K) ≠ 0 by exact_mod_cast hm)).subset ?_
    intro v h' he
    change v.abv m = 1 at he
    exact h' (show v.weight * log (v.abv m) = 0 by rw [he,log_one,mul_zero])
  rw [Place.finsum_split hf] at h
  have hi (v : InfinitePlace K) : (Place.inf v).abv (m:K) = (m:ℝ) := v.map_natCast m
  simp_rw [hi] at h
  rw [← sum_mul,Place.sum_weight_inf,one_mul,
    finsum_eq_sum_of_support_subset (s:=V) _ (by
      intro v h'
      exact of_not_not fun hn => h' (show v.place.weight * log (v.abv m) = 0 by
        rw [hv v hn,log_one,mul_zero]))] at h
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

def loss (S : Gauss.System i) (L : Layout Plane X) (T : X → A)
    (v : FinPlace K) (t : ℝ) :=
  S.mean v t (fun s => S.cold.price.real L (S.arena.emb ∘ T) -
    (S.lab s).price.real L (S.arena.emb ∘ T))

theorem rational_pf (hs : Core S) (L : Layout Plane X) {T : X → A} (hn : T ≠ 0)
    {m : ℕ} (hm : m ≠ 0) (hi : ∀ x, IsIntegral ℤ (i m * T x))
    {M : (K →+* ℂ) → ℝ} (ha : Arch i T M)
    {V : Finset (FinPlace K)} (hv : ∀ v : FinPlace K, v ∉ V → v.abv m = 1)
    {t : ℝ} (ht : 0 < t) :
    (∑ v ∈ V, v.place.weight * loss S L T v t) ≤ t * 𝔼 σ, M σ := by
  have hkm : (m:K) ≠ 0 := by exact_mod_cast hm
  have ha' : Arch i (i m • T) (fun σ => log m + M σ) := by
    intro σ
    have hpos : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_natCast,norm_mul,
      Complex.norm_natCast,← mul_sum,exp_add,exp_log hpos]
    exact mul_le_mul_of_nonneg_left (ha σ) hpos.le
  have him := (map_ne_zero i).mpr hkm
  have pf := hs.pf L (smul_ne_zero him hn) hi ha' V ht
  have hne : S.arena.emb ∘ T ≠ 0 := by
    intro h
    exact hn (funext fun x => (map_eq_zero S.arena.emb).mp (congrFun h x))
  have he : S.arena.emb ∘ (i m • T) = S.arena.emb (i m) • (S.arena.emb ∘ T) := by
    funext x
    simp only [Function.comp_apply, Pi.smul_apply,smul_eq_mul,map_mul]
  have hme := (map_ne_zero S.arena.emb).mpr him
  have hw (v : FinPlace K) :
      loss S L (i m • T) v t = loss S L T v t - t * log (v.abv m) := by
    unfold loss
    rw [← Mean.const (S.mean v t) (t * _),← Mean.sub]
    congr 1
    ext s
    rw [he,real_smul _ _ hme hne,real_smul _ _ hme hne,S.cold_emb,trivAV_eq_one him,
      log_one,S.av_base ht,log_rpow (v.abv.pos hkm)]
    ring
  change (∑ v ∈ V, v.place.weight * loss S L (i m • T) v t) ≤ _ at pf
  simp_rw [hw,mul_sub,mul_left_comm _ t (log _)] at pf
  rw [sum_sub_distrib,← mul_sum,denominator_sum hm hv,expect_add_distrib,
    expect_const univ_nonempty] at pf
  linarith only [pf]

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.rational_pf
