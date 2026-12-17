import UpJetMarkPlaced

namespace Erdos137.PrimeSplit.Placement
open NumberField Filter Finset Real Erdos137.Up.Calendar Erdos137.Up
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Erdos137.Scalar.Frame.Cold.Prior
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k e G D : ℕ} {p₀ : Nat.Primes}
    {C : ℝ} {p : Option (Fin (k+1)) → Nat.Primes}
    {T : ℝ} (m : Mesh T)

def meshPattern (S : Finset ↥m.s) : Pattern ↥S where
  start := fun i => log (m.band i.val).lo
  len := fun i => (m.band i.val).len
  nn i := log_nonneg (m.ge _ i.val.property)
  pos i := (m.band i.val).len_pos
  sep := by
    intro i j hij
    simp only [Band.len_eq]
    rcases m.separation (show i.val ≠ j.val from fun h => hij (Subtype.ext h)) with h|h
    · left; linarith only [log_le_log (m.band i.val).hi_pos h]
    right; linarith only [log_le_log (m.band j.val).hi_pos h]

variable (S : Fin (k+1) → Finset ↥m.s)
    (a : Allocation K C D G e p₀ (ordinary p) (volume (fun j => meshPattern m (S j))))
    (hr : 0 < ordinary p 0)
    (hT : log T ≤ ordinary p 0)
    (s : Fin (k+1))

theorem mesh_start (hT : log T ≤ ordinary p 0) (j : Fin (k+1)) (i : ↥(S j)) :
    (meshPattern m (S j)).start i < ordinary p 0 :=
  (log_lt_log (m.band i.val).pos (m.band i.val).lt).trans_le
    ((log_le_log (m.band i.val).hi_pos (m.top _ i.val.property)).trans hT)

set_option quotPrecheck false
local notation "A₀" => fun j => meshPattern m (S j)

theorem mesh_offer {X Y : ℕ} (l : Parts X Y) (t₀ : ℝ) (t : Extras A₀ a → ℝ)
    {n : ℕ} (z : Fin n ≃ LocalSlots A₀ a s)
    (u : ↥m.s) (hu : u ∈ S s) :
    ∃ i, placed A₀ a hr (mesh_start m S hT) s (log (portion l)) t₀ t (z i) =
      (m.band u).scale (portion l * exp t₀) (mul_pos (portion_pos l) (exp_pos _)) := by
  refine ⟨z.symm (.inl ⟨u,hu⟩),?_⟩
  rw [z.apply_symm_apply,
    placed_active _ _ _ _ _ _ _ _ _ (m.band u) rfl rfl]
  simp only [exp_log (portion_pos l)]

end
end Erdos137.PrimeSplit.Placement
open Erdos137.PrimeSplit.Placement
#print axioms meshPattern
#print axioms mesh_start
#print axioms mesh_offer
