import UpTensorExtension
import UpPolarPairShift
import UpPolarRearAverage
namespace Erdos137.Calibration
open Finset
open scoped Classical BigOperators
noncomputable section

variable {σ L : Type} [Fintype σ] [Nonempty σ] [Fintype L] [Nonempty L] {n : ℕ}

/-- Data at the one interior point. The discrepancy Δ comes from the
completed matrix. Its extension uses the same level as the forward test. -/
structure PairData (g J : σ → L → Fin n → ℝ) (I : σ → L → ℝ)
    (Ext : (L → ℝ) → Prop) (H ξ : ℝ) where
  Q : σ → Fin n → ℝ
  X : σ → L → ℝ
  x : σ → L → ℝ
  d : σ → L → ℝ
  R : σ → L → ℝ
  Δ : σ → L → ℝ
  Y : L → ℝ
  Y' : L → ℝ
  v : L → ℝ
  B : L → ℝ
  u : ℝ
  overhead : ℝ
  τ : ℝ
  increment : ∀ s l, I s l = x s l - X s l
  small : overhead ≤ ξ
  sweep : ∀ l, v l - (u*B l -
    (𝔼 s, extraBill H (innerPoint n H) (J s l) (Q s))/2 + overhead) ≤
    (𝔼 s, (x s l + Y' l))/2 + (𝔼 s, R s l)/2 - (𝔼 s, d s l)
  active : ∀ s l, |d s l - X s l - (H/2)*(∑ i, (g s l i-J s l i))| ≤ ξ/2
  blank : ∀ l, |v l - Y l - (H/2+u)*B l| ≤ ξ/2
  raised : ∀ l, |Y' l - Y l - H*B l| ≤ ξ
  rounded : τ ≤ ξ/2
  loss : ∀ s l, R s l - (X s l + Y l) -
    rearBill H (innerPoint n H) (g s l) (Q s) ≤ Δ s l + τ
  extension : ∀ s, Ext (Δ s)

def PairData.reflect {g J : σ → L → Fin n → ℝ} {I : σ → L → ℝ}
    {Ext : (L → ℝ) → Prop} {H ξ : ℝ} (d : PairData g J I Ext H ξ)
    (ub : ∀ Δ, Ext Δ → (𝔼 l, Δ l) ≤ ξ/2) : Reflected g J I H ξ := by
  have he : I = fun s l => d.x s l - d.X s l := funext fun s => funext (d.increment s)
  rw [he]
  refine combine_reflection g J d.Q d.x d.d d.R d.Y d.v d.B d.Y' d.u d.overhead
    d.small d.sweep d.X d.active d.blank d.raised ?_
  intro s
  exact rear_average (d.R s) (d.X s) d.Y (g s) (d.Q s) (innerPoint n H) H (d.Δ s)
    (d.loss s) (ub _ (d.extension s)) (by linarith only [d.rounded])

variable {A S P : Type} [Fintype A] [Nonempty A] [Fintype P]
    (child : ℕ → S → S → S → Prop)
    (step : S → P → A → ℝ) (p : S → L → (P → A) → ℝ)
    (f : S → L → ((P → A) → ℝ) → ℝ)
    (D : ℝ) (i : ℕ) (x : S) (ε : ℝ)

variable {H : ℝ}
    {M : σ → Type} (allow : ∀ s, M s → Prop)
    (g J : ∀ s, M s → L → Fin n → ℝ) (I : ∀ s, M s → L → (Fin n → ℝ) → ℝ)

theorem select_paired {η ρ ξ : ℝ}
    (hs : ∀ y z, child i x y z → score step p f D z ≤ score step p f D y + η + ρ)
    (hH : 0 ≤ H) (he : 0 ≤ ξ) (hξ : Fintype.card A*(η+ρ) + ε ≤ ξ/2)
    (hc : ∀ s m, allow s m → ∀ l, ConcaveOn ℝ (orderedBox n H)
      (fun h => mainBill h (g s m l) (J s m l) - I s m l h))
    (hu : ∀ s m, allow s m → ∀ h ∈ orderedBox n H,
      Extension child step p f D i x ε (fun l => I s m l h - mainBill h (g s m l) (J s m l)))
    (hr : ∀ m : ∀ s, M s, (∀ s, allow s (m s)) →
      Nonempty (PairData (fun s => g s (m s)) (fun s => J s (m s))
        (fun s l => I s (m s) l (innerPoint n H)) (Extension child step p f D i x ε) H ξ)) :
    ∃ s, ∀ m, allow s m → ∀ h ∈ orderedBox n H,
      |(𝔼 l, mainBill h (g s m l) (J s m l)) - (𝔼 l, I s m l h)| ≤ 2*(n+2:ℝ)*(6*ξ) := by
  have ub (Δ) (e : Extension child step p f D i x ε Δ) : (𝔼 l, Δ l) ≤ ξ/2 :=
    (e.bound child step p f D i x ε hs).trans hξ
  refine reflected_selection allow g J I hH he hc ?_ (fun m hm => ⟨(hr m hm).some.reflect ub⟩)
  intro s m hm h hh
  have ha := ub _ (hu s m hm h hh)
  rw [expect_sub_distrib] at ha
  linarith only [ha,he]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.PairData.reflect
#print axioms Erdos137.Calibration.select_paired
