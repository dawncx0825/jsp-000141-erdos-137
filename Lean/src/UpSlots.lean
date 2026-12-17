import ShiftGalois
import ScalarValid

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Scalar.Sink
open Finset NumberField
open scoped Classical
noncomputable section

variable {X M : ℕ} {G J L : Type} (g : J → G)

def matchesSlot (σ : G) (u : ℝ) (s : J × Cell X) := g s.1 = σ ∧ inside s.2 u

def slot (X : ℕ) (l : G → L) (σ : G) (u : ℝ) : (J × Cell X) ⊕ (L × ℝ) :=
  if h : ∃ s : J × Cell X, matchesSlot g σ u s then .inl h.choose else .inr (l σ,u)

lemma matchesSlot.bounds {σ : G} {u : ℝ} {s : J × Cell X} (hu : 0 < u)
    (h : matchesSlot g σ u s) : 1 ≤ u ∧ u < X := by
  obtain ⟨hl,hr⟩ := (inside_range _ hu).mp h.2
  exact ⟨(Band.bounds _).1.trans hl,hr.trans_le (Band.bounds _).2.2⟩

lemma matchesSlot.only (hg : Function.Injective g) {σ : G} {u : ℝ} {s z : J × Cell X}
    (hu : 0 < u) (h : matchesSlot g σ u s) (hz : matchesSlot g σ u z) : z = s := by
  obtain ⟨h1,h2⟩ := h.bounds g hu
  exact Prod.ext (hg (hz.1.trans h.1.symm))
    ((inside_unique h1 h2 _ hz.2).trans (inside_unique h1 h2 _ h.2).symm)

theorem slot_here (hg : Function.Injective g) (l : G → L) {σ : G} {u : ℝ}
    {s : J × Cell X} (hu : 0 < u) (h : matchesSlot g σ u s) :
    slot g X l σ u = .inl s := by
  rw [slot,dite_eq_left (show ∃ s : J × Cell X, matchesSlot g σ u s from ⟨s,h⟩)]
  exact congrArg Sum.inl (h.only g hg hu (Exists.choose_spec _))

variable {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hf : (X:ℝ) < M-1)
  (h : (ZMod M)ˣ) [Fintype J] (act : J → Gal(E/ℚ)) (side : J → Bool)

def rowValue (Z : ℕ) (p : Tag (Bool × Cell X) (J × Cell X)) (σ : Gal(E/ℚ)) (u : ℝ) :=
  (Price.lift hζ (extensionTest hm h p.1) σ).eval u +
    ∑ s, (Z:ℝ)*p.2 s*(galSingle act s σ).eval u

theorem row_decode (hi : Function.Injective act)
    (ho : ∀ j, (orbit hm hf h).side (side j) = hζ.autToPow ℚ (act j))
    {Y : ℝ} (hy : (X:ℝ) ≤ Y) (Z : ℕ) (p : Tag (Bool × Cell X) (J × Cell X))
    (σ : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) (ht : u < Y) :
    rowValue hζ hm h act Z p σ u =
      (decode (fun s => (side s.1,s.2)) ((orbit hm hf h).extend Y) Z p
        (slot act X (hζ.autToPow ℚ) σ u) : ℝ) := by
  have he : (Price.lift hζ (extensionTest hm h p.1) σ).eval u =
      ((orbit hm hf h).extend Y p.1 (hζ.autToPow ℚ σ,u) : ℝ) :=
    extension_agrees hm h p.1 hf _ hu.le ht
  rw [rowValue,he]
  simp only [single_eval _ _ _ hu]
  by_cases hs : ∃ s : J × Cell X, matchesSlot act σ u s
  · obtain ⟨s,hs⟩ := hs
    obtain ⟨h1,h2⟩ := hs.bounds act hu
    rw [slot_here act hi _ hu hs,sum_eq_single s]
    · rw [ite_eq_left (show act s.1 = σ ∧ inside s.2 u from hs),← hs.1,← ho,
          Rule.core _ hy _ _ h1 h2 s.2 hs.2]
      simp [decode]
    · intro z _ hz
      rw [ite_eq_right (fun (hw : act z.1 = σ ∧ inside z.2 u) => hz (hs.only act hi hu hw)),mul_zero]
    simp
  rw [slot,dite_eq_right hs,sum_eq_zero]
  · simp [decode]
  intro z _
  rw [ite_eq_right (fun (hw : act z.1 = σ ∧ inside z.2 u) => hs ⟨z,hw⟩),mul_zero]

end
end Erdos137.Up
#print axioms Erdos137.Up.slot_here
#print axioms Erdos137.Up.row_decode
