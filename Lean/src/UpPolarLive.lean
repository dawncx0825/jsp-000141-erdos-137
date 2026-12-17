import UpPolarLayers
import ScalarFrameLive
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar Erdos137.Scalar.Frame.Clear
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {W : World L} {K : Type} [Field K] [NumberField K] {n : ℕ}
  {p : Nat.Primes} {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) {s : Jets.Slot p K} {g : Strip b}
  (A : Fin n → Fin n → 𝓞 K)
  (Φ Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (W.Val (fun _ => 𝓞 K)))
  {t : ℝ} {a : Fin n → 𝓞 K} {i : Fin n}

def basis (j : Fin n) : Fin n → 𝓞 K := Pi.single j 1

def paired := Φ.comp (combine A) + Ψ

omit [NumberField K] in
theorem decompose (a : Fin n → 𝓞 K) : a = ∑ j, a j • basis j := by
  funext l
  rw [Finset.sum_apply,sum_eq_single l]
  · simp [basis]
  · intro j _ hj; simp [basis,Pi.single_eq_of_ne hj.symm]
  simp

theorem tap_sum (a : Fin n → 𝓞 K)
    (h : ∀ j, a j ≠ 0 → W.HasTapMod c t 0 (Ψ (basis j))) :
    W.HasTapMod c t 0 (Ψ a) := by
  rw [decompose a,map_sum]
  refine World.hasTapMod_sum fun j _ => ?_
  by_cases hz : a j = 0
  · rw [hz,zero_smul,map_zero]; exact World.hasTapMod_zero
  rw [map_smul]
  exact (h j hz).mul_left _

theorem later_reads (ha : retained i a)
    (h : ∀ j, i ≤ j → W.HasTapMod c t 0 (Ψ (basis j))) :
    W.HasTapMod c t 0 (Ψ a) :=
  tap_sum Ψ a fun j hj => h j (le_of_not_gt fun hlt => hj (ha.2 j hlt))

theorem forward {k l : ℕ} {q : Fin n → ℕ} {d : ℕ → ℝ}
    (h : Match A (selectors K q l) d p.val b.n i a k)
    (hs : s.1 ≤ b.shifts) (ht : 0 ≤ t) (hg : g.Ceil t)
    (hp : ∀ j : Fin n, j.val < k → W.HasTapMod c t 0 (Φ (A j)))
    (hy : ∀ j, W.HasTapMod c t 0 (Ψ (basis j)))
    (hm : ∀ j, l ≤ q j → 2*q j ≤ b.n ∧ actual T W c s g (q j) (Φ (basis j))) :
    actual T W c s g l (paired A Φ Ψ a) := by
  obtain ⟨x,hx,z,he⟩ := h.2.2.1
  have hx' : actual T W c s g l (Φ (combine A a)) := by
    refine actual_span T Φ ?_ hx he
    rintro _ (⟨j,rfl⟩|⟨j,hj,rfl⟩)
    · obtain ⟨hn,h₁⟩ := hm j.val j.property
      exact World.Supplies.mono h₁ (pull_mono T.lit (jet_order T c.J hs hn j.property _))
    exact (hp j hj).hasResidue_exact ((T.ceil_jet c.J s l hg).pull ht T.lit)
  let Q := ((T.jet c.J s l g).pull T.lit).raw.focus c.I 0
  have h₁ : W.HasResidue Q (Φ (combine A a)) := hx'
  have h₂ := (tap_sum Ψ a fun j _ => hy j).hasResidue_exact
    ((T.ceil_jet c.J s l hg).pull ht T.lit)
  exact h₁.add h₂

theorem eliminate_blank {l : ℕ} (ha : retained i a)
    (ht : 0 ≤ t) (hg : g.Ceil t)
    (hp : ∀ j, i < j → W.HasTapMod c t 0 (Ψ (basis j)))
    (h : actual T W c s g l (Ψ a)) :
    actual T W c s g l (Ψ (basis i)) := by
  have hu : W.HasTapMod c t 0 (Ψ (basis i - a)) := by
    refine tap_sum Ψ _ fun j hj => hp j (lt_of_not_ge ?_)
    intro hji
    apply hj
    rcases hji.eq_or_lt with rfl|hlt
    · simp [basis,ha.1]
    simp [basis,Pi.single_eq_of_ne hlt.ne,ha.2 j hlt]
  rw [map_sub] at hu
  let Q := ((T.jet c.J s l g).pull T.lit).raw.focus c.I 0
  have h₁ : W.HasResidue Q (Ψ a) := h
  have h₂ : W.HasResidue Q (Ψ (basis i) - Ψ a) := hu.hasResidue_exact
    ((T.ceil_jet c.J s l hg).pull ht T.lit)
  have hh := h₂.add h₁
  rw [sub_add_cancel] at hh
  exact hh

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.forward
#print axioms Erdos137.Calibration.later_reads
#print axioms Erdos137.Calibration.eliminate_blank
