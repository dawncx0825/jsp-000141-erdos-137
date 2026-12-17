import ScalarCoreBudget
import ScalarRule

namespace Erdos137.Scalar.Sink.Family
open Erdos137.Relative Core Setting
open scoped Classical
noncomputable section
variable {G K M : Type} [Field K] {X : ℕ} (F : Family G K M X)

abbrev Table := ∀ m, (F.J m × Cell X) → (F.J m × Cell X) → ℝ

def joined (p : F.Table) (s z : BandSlot G X) :=
  let a := F.slots.symm s
  let b := F.slots.symm z
  if h : b.1 = a.1 then p a.1 a.2 (h ▸ b.2) else 0

theorem joined_apply (p : F.Table) (m : M) (x y : F.J m × Cell X) :
    F.joined p ((F.slice m).slot x) ((F.slice m).slot y) = p m x y := by
  change F.joined p (F.slots ⟨m,x⟩) (F.slots ⟨m,y⟩) = _
  let d (a b : F.Slot) := if h : b.1 = a.1 then p a.1 a.2 (h ▸ b.2) else 0
  have h := congrArg₂ d (F.slots.symm_apply_apply ⟨m,x⟩) (F.slots.symm_apply_apply ⟨m,y⟩)
  exact h.trans (show d ⟨m,x⟩ ⟨m,y⟩ = p m x y by simp [d])

def values (r w : ℕ) : F.Table :=
  fun m => prodCost (((F.slice m).setting (F.A m) (F.det m)).levels (r*w) 0 0) +
    (fun s z => ((F.slice m).envelope (F.A m) (F.det m)).cost s z r w)

def Compatible (σ : G → G) : Prop :=
  ∀ m j, ∃ k, (F.slice m).label k =
      (σ ((F.slice m).label j).1,((F.slice m).label j).2) ∧
    (F.slice m).side j ≠ (F.slice m).side k

variable (r w : ℕ) (σ : G → G)

theorem entries (m : M) (s z : F.J m × Cell X)
    (hs : ((F.slice m).label s.1).2 = ((F.slice m).label z.1).2) (b : Bool)
    (hb : decide (s.1=z.1) = b) :
    F.joined (F.values r w) ((F.slice m).slot s) ((F.slice m).slot z) =
      (graph σ X).entry r w b ((F.slice m).slot s) ((F.slice m).slot z) := by
  rw [joined_apply,values,Pi.add_apply,Pi.add_apply,Envelope.start_cost,
    Envelope.cost_eq _ s z hs]
  let B := (F.slice m).setting (F.A m) (F.det m)
  have ht : decide (B.tag s = B.tag z) = b := hb
  have h₁ := (F.slice m).cast_orders (F.A m) (F.det m) s
  have h₂ := (F.slice m).cast_orders (F.A m) (F.det m) z
  rw [ht,h₁.1,h₁.2,h₂.1,h₂.2]
  simp only [Arch.entry,graph,Nat.cast_mul,mul_assoc]

theorem straight (g : G) (b : Bool) (s t : Cell X) :
    F.joined (F.values r w) (g,b,s) (g,b,t) =
      (graph σ X).entry r w true (g,b,s) (g,b,t) := by
  obtain ⟨⟨m,j⟩,he⟩ := F.labels.surjective (g,b)
  rw [F.agree] at he
  have h := F.entries r w σ m (j,s) (j,t) rfl true (by simp)
  simpa only [Slice.slot,he] using h

theorem reversed (hσ : F.Compatible σ) (g : G) (b : Bool) (s t : Cell X) :
    F.joined (F.values r w) (g,b,s) (σ g,b,t) =
      (graph σ X).entry r w false (g,b,s) (σ g,b,t) := by
  obtain ⟨⟨m,j⟩,he⟩ := F.labels.surjective (g,b)
  rw [F.agree] at he
  obtain ⟨k,hk,hn⟩ := hσ m j
  have hn' : j ≠ k := fun h => hn (congrArg (F.slice m).side h)
  have h := F.entries r w σ m (j,s) (k,t) (by simp [hk]) false (by simp [hn'])
  simpa only [Slice.slot,hk,he] using h

end
end Erdos137.Scalar.Sink.Family
