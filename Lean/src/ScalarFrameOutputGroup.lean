import ScalarFrameOutputBound

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open scoped Classical BigOperators
noncomputable section

/-- Data for one letter group. The alphabet, circuit, depth schedule, and
prime passes are fixed before the maps, modulus and cut of any query. -/
structure GroupData (K Q : Type) [Field K] [NumberField K] (n : ℕ)
    (J : Sector) (h : ℝ) where
  ι : Type
  [fin : Fintype ι]
  P : Type
  Z : Type
  [fZ : Fintype Z]
  p : Q → P → Fin n → ι
  S : ι → Sector
  e : ℝ
  H : Q → ℝ
  weight : P → ℝ
  I : P → Fin n → Sector
  d : ℕ
  T : Finset P
  F : Factory K Z Q n e H weight I d T J
  hs : ∀ q l i, S (p q l i) = I l i
  t : ℝ
  ht : 0 ≤ t
  hu : ∀ q, h ≤ levelTop (H q) d
  hv : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t
  u : Tape K ι S t
  ds : List (Pass K ι p t)

attribute [instance] GroupData.fin GroupData.fZ

namespace GroupData
variable {K Q : Type} [Field K] [NumberField K] {n : ℕ} {J : Sector} {h : ℝ}
    (g : GroupData K Q n J h) [Fintype Q]

def start := current g.u g.F g.hs
def finish := current (play g.u g.ds) g.F g.hs
def error := budget g.F g.S (size g.F.b g.u)
  (accumulated g.u density) (accumulated g.u correction) g.ds

omit [Fintype Q] in
theorem legal_pow {N m i : ℕ} (hc : (primes g.ds).Coprime N)
    (hm : m = 0 ∨ m ∣ N^i) : legal g.ds m :=
  hm.imp_right fun hd => Nat.Coprime.of_dvd_right hd (hc.pow_right i)

variable [Profiles] [Nonempty Q] [NeZero n] (B : WindowPrice.System K)
    {R U : Type} (r : R → Query K (Q → Vec K n) J) (s : U → Query K (Q → Vec K n) J)

theorem all_routes (hm : ∀ j, legal g.ds (r j).m) (hr : ∀ j, (r j).t ≤ h) :
    Route B r g.start g.finish g.error :=
  route_bound g.u g.ds g.F g.hs B g.ht g.hu g.hv r hm hr le_rfl

/-- A fixed modular family and arbitrary linear full rows can be queried
jointly. No error is charged per row. -/
theorem with_rows (hm : ∀ j, legal g.ds (r j).m) (hr : ∀ j, (r j).t ≤ h)
    (hs : ∀ j, (s j).m = 0) (ht : ∀ j, (s j).t ≤ h)
    {ρ : ℝ} (he : g.error ≤ ρ) :
    Route B (Sum.elim r s) g.start g.finish ρ := by
  refine (g.all_routes B (Sum.elim r s) ?_ ?_).mono he
  · exact Sum.rec hm (fun j => Or.inl (hs j))
  · exact Sum.rec hr ht

end GroupData
end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms GroupData.legal_pow
#print axioms GroupData.all_routes
#print axioms GroupData.with_rows
