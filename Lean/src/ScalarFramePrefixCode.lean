import ScalarFrameCutFresh
import OAI.NumberTheory.Beal.SectorTap
import OAI.NumberTheory.Beal.SectorTap.SweepPrice
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k : ℕ}

def digits (z : ℂ) : ℤ := ⌊z.re + z.im⌋

def adjusted (k : ℕ) (σ : K →+* ℂ) (u : 𝓞 K) (v : ℂ) : ℂ :=
  (σ u - v) / k

/-- With the residue and a common predictor available, send quantized errors
directly. No integral rounding of the predictor is needed. -/
theorem same_prefix (hk : 0 < k) (u v : 𝓞 K) (a : (K →+* ℂ) → ℂ)
    (hm : modO k u = modO k v)
    (hc : ∀ σ, digits (adjusted k σ u (a σ)) = digits (adjusted k σ v (a σ))) : u = v := by
  have hd := modO_eq_zero.mp (show modO k (u-v) = 0 by rw [map_sub,hm,sub_self])
  obtain ⟨x,hx⟩ := hd
  suffices x = 0 by rw [this,mul_zero] at hx; exact sub_eq_zero.mp hx
  have h (σ : K →+* ℂ) : |(σ x).re + (σ x).im| < 1 := by
    have e : adjusted k σ u (a σ) - adjusted k σ v (a σ) = σ x := by
      rw [adjusted,adjusted,← sub_div,sub_sub_sub_cancel_right,← map_sub]
      have hx' : (u:K) - v = k * (x:K) := by exact_mod_cast hx
      rw [hx',map_mul,map_natCast,mul_comm,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
    rw [← e,Complex.sub_re,Complex.sub_im,sub_add_sub_comm]
    exact Int.abs_sub_lt_one_of_floor_eq_floor (hc σ)
  by_contra hne
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm hne
  have hp := abs_lt.mp (h σ)
  have hn := abs_lt.mp (h ((starRingEnd ℂ).comp σ))
  simp only [RingHom.comp_apply, Complex.conj_re, Complex.conj_im] at hn
  refine (hσ.trans (Complex.norm_le_abs_re_add_abs_im _)).not_gt ?_
  rw [abs_eq_max_neg, abs_eq_max_neg, max_add, add_max, add_max, max_lt_iff, max_lt_iff,
    max_lt_iff]
  exact ⟨⟨hp.2,hn.2⟩,⟨by linarith, by linarith⟩⟩

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L} {H : ℝ}

theorem at_prefix (hk : 0 < k) {x : W.Val (fun _ => 𝓞 K)}
    {a : W.Val (fun _ => (K →+* ℂ) → ℂ)}
    (hm : W.At (up H) (fun i w => modO k (x i w))) (ha : W.At (up H) a)
    (hc : ∀ σ, W.At (up H) (fun i w => digits (adjusted k σ (x i w) (a i w σ)))) :
    W.At (up H) x := by
  have ht : W.At (up H) (fun i w σ => digits (adjusted k σ (x i w) (a i w σ))) :=
    World.at_pi.mpr hc
  refine ((hm.pair ha).pair ht).of_factors (.of_forall fun i w z he => ?_)
  obtain ⟨he',hcodes⟩ := Prod.mk.inj he
  obtain ⟨hm',ha'⟩ := Prod.mk.inj he'
  refine same_prefix hk _ _ (a i w) hm' fun σ => ?_
  simpa only [ha'] using congrFun hcodes σ

end
end Erdos137.Scalar.Frame.Cold
