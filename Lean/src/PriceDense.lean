import PriceFlagWave
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open NumberField Real Scalar Erdos137.Relative
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
  (v : FinPlace K) (P : Prism v.resPrime K)

theorem weight_from_below {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    ∃ x : P.R, P.isTeich x ∧ x ≠ 0 ∧ P.w (0,emb v 1) x ≤ t ∧ t - ε < P.w (0,emb v 1) x := by
  rcases ht.eq_or_lt with ht|ht
  · have h := teich_weight v P (w:=0) (χ:=1) le_rfl (by simp) (0,emb v 1)
    exact ⟨_,P.isTeich_teich ..,h.1,h.2.1.le.trans ht.le,by rw [h.2.1,←ht];linarith⟩
  let a := max 0 (t-ε)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : a < t := max_lt ht (sub_lt_self _ he)
  obtain ⟨w,hw,h₁,χ,hχ⟩ := scale_dense v.resPrime a (t-a) (sub_pos.mpr hb)
  have h := teich_weight v P (ha.trans hw.le) hχ (0,emb v 1)
  refine ⟨_,P.isTeich_teich ..,h.1,h.2.1.le.trans ?_,?_⟩
  · linarith only [h₁]
  rw [h.2.1]
  exact (le_max_right _ _).trans_lt hw

theorem dense_bound {a t : ℝ} (ht : 0 ≤ t) (F : ℝ → ℝ) (hc : Continuous F)
    (h : ∀ x : P.R, P.isTeich x → x ≠ 0 → P.w (0,emb v 1) x ≤ t →
      a ≤ F (P.w (0,emb v 1) x)) : a ≤ F t := by
  by_contra! he
  obtain ⟨ε,hε,hc'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=t))
    (a-F t) (sub_pos.mpr he)
  obtain ⟨x,hx,hn,hl,hu⟩ := weight_from_below v P ht hε
  have hh := hc' (x:=P.w (0,emb v 1) x) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
  rw [Real.dist_eq] at hh
  linarith only [(abs_lt.mp hh).2,h x hx hn hl]

end
end Erdos137.Price
#print axioms Erdos137.Price.dense_bound
