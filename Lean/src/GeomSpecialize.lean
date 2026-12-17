import GeomPrune
import OAI.NumberTheory.Beal.Gauss.Arch

/-! Specialization of the extra indeterminate D at 1 in a tensor
power. The coefficient at α is the sum over the exact finite fiber
of exponents lying over α, including all powers of D. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Tensor
open Gauss Finset
open scoped Classical BigOperators
noncomputable section

variable {ν A X : Type} [Field A] [Finite ν]

def shadow (e : Option ν →₀ ℕ) : ν →₀ ℕ :=
  e.comapDomain some (Option.some_injective ν).injOn

def fill (w : ν → ℝ) : Option ν → ℝ := fun o => o.elim 0 w
def coord (o : Option ν) : MvPolynomial ν A := o.elim 1 MvPolynomial.X
def specialize : MvPolynomial (Option ν) A →+* MvPolynomial ν A :=
  MvPolynomial.eval₂Hom MvPolynomial.C coord

omit [Finite ν] in
lemma shadow_apply (e : Option ν →₀ ℕ) (i : ν) : shadow e i = e (some i) := rfl

lemma wt_fill (e : Option ν →₀ ℕ) (w : ν → ℝ) : wt e (fill w) = wt (shadow e) w := by
  let := Fintype.ofFinite ν
  change e.sum (fun j n => n * fill w j) = (shadow e).sum (fun j n => n * w j)
  rw [Finsupp.sum_fintype _ _ (by simp),Finsupp.sum_fintype _ _ (by simp),Fintype.sum_option]
  simp [fill,shadow_apply]

lemma mon_spec (e : Option ν →₀ ℕ) (a : A) :
    mon e coord * MvPolynomial.C a = MvPolynomial.monomial (shadow e) a := by
  let := Fintype.ofFinite ν
  rw [MvPolynomial.monomial_eq,mul_comm]
  unfold mon
  rw [Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp),Fintype.prod_option]
  simp [coord,shadow_apply]

theorem coeff_spec (P : MvPolynomial (Option ν) A) (d : ν →₀ ℕ)
    {D : Finset (Option ν →₀ ℕ)} (hd : P.support ⊆ D) :
    (specialize P).coeff d = ∑ e ∈ D.filter (fun e => shadow e = d), P.coeff e := by
  rw [specialize,expand hd]
  refine (MvPolynomial.coeff_sum univ (fun e : D => mon e.val coord * MvPolynomial.C (P.coeff e.val)) d).trans ?_
  rw [Finset.sum_filter,
    ← Finset.sum_attach D (fun e => if shadow e = d then P.coeff e else 0)]
  exact sum_congr rfl fun e _ => by rw [mon_spec,MvPolynomial.coeff_monomial]

theorem coeff_fiber (P : X → MvPolynomial (Option ν) A)
    {T : X → MvPolynomial ν A} (ht : ∀ x, specialize (P x) = T x)
    (n : ℕ) (d : ν →₀ ℕ) {D : Finset (Option ν →₀ ℕ)}
    (hd : ∀ x, (tpow P n x).support ⊆ D) :
    coeff (tpow T n) d =
      ∑ e : D.filter (fun e => shadow e = d), coeff (tpow P n) e.val := by
  funext x
  have h : specialize (tpow P n x) = tpow T n x := by simp [tpow,tpi,ht]
  rw [Finset.sum_apply]
  change (tpow T n x).coeff d = _
  rw [← h,coeff_spec _ d (hd x),← Finset.sum_attach]
  rfl

theorem radius_identity (e : Option ν →₀ ℕ) (d : ν →₀ ℕ) (hd : shadow e = d)
    (w w₂ : ν → ℝ) (w₁ r : Option ν → ℝ) (q t : ℝ) (ht : 0 < t)
    (hr : t • r = w₁ - fill w + q • fill (w₂ - w)) :
    wt e r = (wt e w₁ - wt d w + q*(wt d w₂-wt d w))/t := by
  rw [eq_div_iff ht.ne',mul_comm,← smul_eq_mul,← map_smul,hr,map_add,map_sub,
    map_smul,wt_fill,wt_fill,hd,map_sub,smul_eq_mul]

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.coeff_fiber
#print axioms Erdos137.Relative.Newton.radius_identity
