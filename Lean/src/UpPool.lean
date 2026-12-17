import UpCatalog
import UpCurrent
import UpTollMean

namespace Erdos137.Up
open OAI.NumberTheory.Beal Cone WindowPrice NumberField Finset Erdos137.Price
open Erdos137.Relative.Joint
open scoped Classical BigOperators
noncomputable section

variable {E : Type} [Field E] [NumberField E] {X : Type} {A : Env X}
  {I : Type} [Fintype I] {t κ : ℝ} (m : Mesh t) (W : I → Actual E)
  (c : I → ℝ) (hc : ∀ i, 0 < c i) (hk : 0 < κ)
  {b : ℕ} (hb : 0 < b) {ω : I → ℝ} (C : ∀ i, Current E A b (ω i))
  (H : ℝ) {Y : I → ℝ} (hy : ∀ i, 0 ≤ Y i)

def live (i : I) := Nonempty (m.Marked (W i))

def groups (hc : ∀ i, 0 < c i) (hk : 0 < κ) (hb : 0 < b) (hy : ∀ i, 0 ≤ Y i)
    (i : {i // live m W i}) : Batch E A :=
  (C i).batch (m.pieces (W i) i.property (mul_pos (hc i) hk)) H hb (hy i)

variable (p : Padding) (rest : Test E A)

def pool (hc : ∀ i, 0 < c i) (hk : 0 < κ) (hb : 0 < b) (hy : ∀ i, 0 ≤ Y i) :=
  catalog (live m W) (groups m W c C H hc hk hb hy) p rest

variable [Finite X] [Nonempty X]

theorem pool_admissible (hr : ∀ i, (C i).square ≤ (Y i)^2) :
    ∀ i, ((pool m W c C H p rest hc hk hb hy).group i).Admissible := by
  intro i
  let j := (Fintype.equivFin {i // live m W i}).symm i
  exact (C j).admissible hb (m.pieces (W j) j.property (mul_pos (hc j) hk)) H (hy j) (hr j)

omit [Nonempty X] in
theorem pool_cost :
    (pool m W c C H p rest hc hk hb hy).budget κ loose = κ * rest.fee +
    (∑ i, κ * (edgeTest (groups m W c C H hc hk hb hy i) p).fee) +
    ∑ i, ω i*b*leafToll m (W i) (hc i) hk (Y i) := by
  apply catalog_price (live m W) (groups m W c C H hc hk hb hy) p rest κ loose
    (fun i => ω i*b*leafToll m (W i) (hc i) hk (Y i))
  · intro i
    erw [leafToll,dite_eq_left i.property]
    rfl
  · intro i hi
    erw [leafToll,dite_eq_right hi,mul_zero]

end
end Erdos137.Up
#print axioms Erdos137.Up.pool_admissible
#print axioms Erdos137.Up.pool_cost
