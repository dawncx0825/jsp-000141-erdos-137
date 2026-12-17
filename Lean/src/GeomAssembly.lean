import GeomPayoff
import GeomCombine

/-! Assembly of corrected tensors at a fixed degree. Auxiliary losses
are controlled using δ/2 in the denominator estimate and 5ε < δ.
The original unscaled corrections are b times the integral U. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section

variable {A K X : Type} [Field A] [Field K] [NumberField K]
  [Fintype X] {i : K →+* A} {S : Gauss.System i}

theorem assemble (hS : Core S) (L : Layout Plane X)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {W V : Finset (FinPlace K)} (hd : Disjoint W V)
    {n t ε δ : ℝ} (hn : 0 < n) (ht : 0 < t) (he : 0 < ε) (hδ : 5*ε < δ)
    (hsmall : err s (InfinitePlace K) ≤ n*ε)
    (hsize : log (1 + Fintype.card (InfinitePlace K) : ℝ) ≤ n*ε)
    (C a D R F : ℝ)
    (H : ∀ v : FinPlace K, S.Ω v t → ℝ) (hb : ∀ v, Mean.Bdd (H v))
    (hR : ∀ v ∈ W, ∀ ω, C-t*R ≤ H v ω)
    (G : InfinitePlace K → ℝ) (hF : ∀ w, F-R ≤ (G w + D)/t)
    (T : X → A) (hT : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (hc : a+n*(C-ε) ≤ cost S S.cold L T)
    (hc' : cost S S.cold L T ≤ a+n*(C+ε))
    (hw : ∀ v ∈ W, ∀ ω : S.Ω v t, cost S (S.lab ω) L T ≤ a+n*(H v ω+ε))
    (U : InfinitePlace K → X → A) (b : K)
    (hU : ∀ j x, IsIntegral ℤ (U j x))
    (hUc : ∀ j, U j ≠ 0 → cost S S.cold L (U j) ≤ a+n*(C-δ+2*ε))
    (hUa : ∀ j (σ : A →+* ℂ), ∑ x, ‖σ (U j x)‖ ≤ exp (n*ε + n*F))
    (ha : ∀ (w : InfinitePlace K) (σ : A →+* ℂ), σ.comp i = w.embedding →
      ∑ x, ‖σ ((T - i b • U w) x)‖ ≤ exp (n*ε + n/t*(G w + D)))
    {m : ℕ} (hm : m ≠ 0) (hmv : ∀ v : FinPlace K, v ∉ V → v.abv m = 1)
    (hml : ∀ v : FinPlace K, -log (v.abv m) ≤ δ/(2*t)*n)
    (hz : ∀ x : InfinitePlace K → ℂ, ∃ z : 𝓞 K,
      (∀ w : InfinitePlace K, ‖w.embedding ((z:K)/m) - x w‖ ≤ exp (-R*n)) ∧
      (∀ v ∈ W, v.abv ((z:K)/m) ≤ exp (-R*n))) :
    (∑ v ∈ W, v.place.weight * localGap S t C H v) ≤
      (𝔼 σ : K →+* ℂ, G (InfinitePlace.mk σ)) + D +
      (2*t + 4*(mass W + mass V))*ε := by
  choose z h₁ h₂ using fun j : InfinitePlace K =>
    hz (fun w => if w = j then w.embedding b else 0)
  let y (j : InfinitePlace K) := (z j : K)/m
  let B := T - ∑ j, correction i y U j
  have he' : n*(5*ε) < n*δ := mul_lt_mul_of_pos_left hδ hn
  have hne : B ≠ 0 ∧ cost S S.cold L T ≤ cost S S.cold L B + err s (InfinitePlace K) :=
    cold_survives S L hs hL T hT y U fun j h => by linarith only [hUc j h,he',hc,hsmall,mul_pos hn he]
  have hm' : (m:K) ≠ 0 := by exact_mod_cast hm
  have hbi (x : X) : IsIntegral ℤ (i m * B x) := by
    simp only [B,Pi.sub_apply,Finset.sum_apply,mul_sub,mul_sum]
    refine IsIntegral.sub ((show IsIntegral ℤ (i m) by rw [map_natCast]; exact isIntegral_natCast m).mul
      (hi x)) (IsIntegral.sum _ fun j _ => ?_)
    rw [correction,Pi.smul_apply,smul_eq_mul,← mul_assoc,← map_mul,
      show (m:K)*y j = z j by unfold y; field_simp]
    exact ((z j).property.map i.toIntAlgHom).mul (hU j x)
  have har : Arch i B (fun σ => n/t*(G (InfinitePlace.mk σ)+D)+2*n*ε) := by
    have h := arch_combine i T U b y (fun w => n*ε + n/t*(G w + D))
      (R:=R*n) (F:=n*ε+n*F) (fun w => by
        have := mul_le_mul_of_nonneg_left (hF w) hn.le
        rw [← mul_div_assoc,← div_mul_eq_mul_div] at this
        linarith) ha hUa (fun j w => by rw [← neg_mul]; exact h₁ j w)
    intro σ
    exact (h σ).trans (exp_le_exp.mpr (by linarith only [hsize]))
  have hpf := rational_pf hS L hne.1 hm hbi har
    (V:=W ∪ V) (fun v h => hmv v (fun hv => h (mem_union_right _ hv))) ht
  refine payoff hS L hd hn ht C a ε D H hb (fun σ => G (InfinitePlace.mk σ))
    (by linarith only [hc,hne.2,hsmall]) ?_ ?_ hpf
  · intro v hv ω
    refine le_trans (local_perturb hS L hs hL T y U ht ω _ hU ?_ (hw v hv ω) hne.1)
      (by linarith only [hsmall])
    intro j hj hy
    have hlog := (log_le_iff_le_exp (v.abv.pos hy)).mpr (h₂ j v hv)
    linarith only [hUc j hj,mul_le_mul_of_nonneg_left hlog ht.le,
      mul_le_mul_of_nonneg_left (hR v hv ω) hn.le,he',mul_pos hn he]
  · intro v _ ω
    have hT' : cost S (S.lab ω) L T ≤ a+n*(C+ε) := (hS.dom ω L hi).trans hc'
    refine le_trans (local_perturb hS L hs hL T y U ht ω _ hU ?_ hT' hne.1)
      (by linarith only [hsmall])
    intro j hj hy
    have hz' : (z j : K) ≠ 0 := fun h => hy (by simp [y,h])
    have hlog : log (v.abv (y j)) ≤ δ/(2*t)*n := by
      unfold y; rw [map_div₀,log_div (v.abv.pos hz').ne' (v.abv.pos hm').ne']
      linarith only [hml v,log_nonpos (v.abv.nonneg _) (v.abv_le_one (z j))]
    have hp := mul_le_mul_of_nonneg_left hlog ht.le
    rw [show t*(δ/(2*t)*n) = δ*n/2 by field_simp] at hp
    linarith only [hUc j hj,hp,he',mul_pos hn he]

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.assemble
