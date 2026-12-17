import ScalarScale

/- The actual request tables of each cluster may be different. A
missing sink can be paired with zero orders at the same cap. -/
namespace Erdos137.Scalar.Sink
open Real Finset Erdos137.Relative Erdos137.Shift.Band
open scoped Classical
noncomputable section
variable {G K I L : Type} [Field K] {X M : ℕ}

structure Lines (J : Type) (R : Rule X M L) (Y : ℝ) (Z : ℕ) where
  T : ℕ → Request (J × Cell X) (Bool × Cell X) (L × ℝ)
  D : ℕ → Request (J × Cell X) (Bool × Cell X) (L × ℝ)
  source : ∀ i, (T i).D = R.extend Y
  sink : ∀ i, (D i).D = R.extend Y
  ht : ∀ i, (T i).Z = Z
  hd : ∀ i, (D i).Z = Z

namespace Request
variable {S C U : Type} (P : Request S C U)

/-- Pad the position of the initial copy with a formal sink of
zero orders, to charge the unpaired source on its own. -/
def mute : Request S C U := { P with
  H := 0, L := 0, le := le_rfl, cap := fun _ => Nat.zero_le _ }

theorem mute_edges (w k : ℕ) (s : S) (x : U) :
    P.mute.sink.edges w k (.inl s) (.inr x) = 0 := by
  have h := P.mute.sink.mixed w k s x
  exact Nat.eq_zero_of_le_zero (by simpa [sink,mute] using h)
end Request

variable [Fintype I] [Countable L]

theorem family_cost (F : Family G K I X) (R : I → Rule X M L)
    (Y : ℝ) (Z : ℕ) (A : ∀ m, Lines (F.J m) (R m) Y Z)
    (n r d e w k : ℕ) (B : ℝ) (hn : 0 < n) (hx : 1 ≤ X)
    (hm : 2*(X:ℝ) ≤ M-1) (hz : (Z:ℝ) ≤ B*n)
    (ht : ∑ m, Fintype.card (F.J m) = e)
    (hj : ∀ m, Fintype.card (F.J m) ≤ 2*d) :
    (∑ m, ∑ l ∈ range ((1+r*(2*Fintype.card (F.J m)))*(n+1)),
      pairCost (R m) ((A m).T l) ((A m).D l) w k (F.slice m).side) ≤
      e*(tailScale r d X B M*index n) := by
  have hm' : 1 < M := by
    have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
    exact_mod_cast (show (1:ℝ) < M by linarith)
  refine sum_scale n r d X M e Z B hn hx hm' hz _ ht hj
    (fun m l => pairCost (R m) ((A m).T l) ((A m).D l) w k (F.slice m).side) ?_
  intro m l _
  let : MeasurableSpace L := ⊤
  let : MeasurableSingletonClass L := ⟨fun _ => trivial⟩
  let : MeasurableSpace (F.J m × Cell X) := ⊤
  let : MeasurableSingletonClass (F.J m × Cell X) := ⟨fun _ => trivial⟩
  have h := pairCost_le (R m) Y ((A m).T l) ((A m).D l) ((A m).source l)
    ((A m).sink l) (((A m).hd l).trans ((A m).ht l).symm) w k (F.slice m).side hx hm
  rw [(A m).ht l] at h
  exact h

end
end Erdos137.Scalar.Sink
