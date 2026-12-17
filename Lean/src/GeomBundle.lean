import GeomNewton
import GeomExtract

/-! Simultaneous two-state cuts of S §A5. The degree and the original
coefficient are independent of the archimedean place. The corrections
are valid for every extension of its chosen embedding. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section

variable {ν A B K X : Type} [Field A] [Field B] [Field K] [Finite ν] [Fintype X]
  {a : Arena A B} {p : PriceAt B} {i : K →+* A} {T : X → MvPolynomial ν A}
  {w : ν → ℝ} {t q : ℝ}

structure Shift (i : K →+* A) (T : X → MvPolynomial ν A) (w : ν → ℝ) (t q : ℝ) where
  η : K →+* ℂ
  P : X → MvPolynomial (Option ν) A
  spec : ∀ x, specialize (P x) = T x
  w₁ : Option ν → ℝ
  w₂ : ν → ℝ
  M : (K →+* ℂ) → ℝ
  radius : (K →+* ℂ) → Option ν → ℝ
  arch : PolyArch i P radius M
  radii : t • radius η = w₁ - fill w + q • fill (w₂ - w)

def Shift.price (a : Arena A B) (p : PriceAt B) (L : Layout Plane X)
    (g : Shift i T w t q) :=
  t*g.M g.η + (poly a p L g.P g.w₁ - poly a p L T w) +
    q*(poly a p L T g.w₂ - poly a p L T w)

def Shift.Cut (a : Arena A B) (p : PriceAt B) (L : Layout Plane X)
    (g : Shift i T w t q) (n : ℕ) (d : ν →₀ ℕ) (ε δ : ℝ) : Prop :=
  ∃ U : (Fin n → X) → A,
    (∃ J : Finset (Option ν →₀ ℕ),
      log J.card ≤ n*ε ∧ U = ∑ e ∈ J, coeff (tpow g.P n) e) ∧
    (U ≠ 0 → p.price.real (L.pow n) (a.emb ∘ U) ≤
      wt d w + n*(poly a p L T w - δ + 2*ε)) ∧
    ∀ σ : A →+* ℂ, σ.comp i = g.η →
      (∑ x, ‖σ ((coeff (tpow T n) d - U) x)‖) ≤
        exp (n*ε + (n/t)*(g.price a p L + (1+q)*δ))

theorem simultaneous {ι : Type} [Finite ι]
    (hp : Good a p) (L : Layout Plane X) (hn : T ≠ 0)
    (g : ι → Shift i T w t q) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 2*ε < δ) (ht : 0 < t) (hq : 0 ≤ q) :
    ∀ᶠ n in atTop, ∃ d, PowerCoeff L T ε n d ∧
      n * poly a p L T w ≤
        p.price.real (L.pow n) (a.emb ∘ coeff (tpow T n) d) - wt d w + n * ε ∧
      ∀ j, (g j).Cut a p L n d ε δ := by
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  have hw := p.price.width_nonneg _ hs
  have ho := eventually_all.mpr (fun j => small_overhead (g j).P
    (add_nonneg hw zero_le_one) hε)
  filter_upwards [extract_eventually hp L hn w hε,ho] with n h₁ h₂
  obtain ⟨d,he,hc⟩ := h₁
  refine ⟨d,he,hc,fun j => ?_⟩
  obtain ⟨_,D,hD,hd⟩ := h₂ j
  obtain ⟨U,⟨J,hJ,hU⟩,hP,hA⟩ := cut_poly hp L hs hL T (g j).P
    (g j).spec hδ ht hq he hc hD (g j).arch (g j).η (g j).radii
  have hlog (k : ℕ) : 0 ≤ log k := by
    by_cases hk : k = 0
    · simp [hk]
    exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
  have h₃ : log D.card ≤ n*ε := by
    linarith only [hd,mul_nonneg hw (hlog D.card)]
  refine ⟨U,⟨J,?_,hU⟩,fun h => (hP h).trans ?_,fun σ hσ => (hA σ hσ).trans ?_⟩
  · by_cases hj : J.card = 0
    · rw [hj,Nat.cast_zero,log_zero]
      positivity
    exact (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
      (Nat.cast_le.mpr (card_le_card hJ))).trans h₃
  · linarith only [hd,hlog D.card]
  · rw [exp_add]
    by_cases hx : D.card = 0
    · rw [hx,Nat.cast_zero,zero_mul]
      positivity
    have h : (D.card:ℝ) ≤ exp (n*ε) := (log_le_iff_le_exp
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx))).mp h₃
    exact mul_le_mul_of_nonneg_right h (exp_pos _).le

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.simultaneous
