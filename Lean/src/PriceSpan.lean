import PriceDescent

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {β : Type} [Finite β]
  {s : Jets.Slot p K} {g : Strip b} {j : ℕ}

abbrev Form (B β : Type) [CommRing B] := (β → B) →ₗ[B] B

section
variable {B : Type} [CommRing B] [Finite B]
  (Q : BProbe L I (fun _ => B))
  (A : BProbe L I (fun _ => β → B))

def knownForms (hQ : Q.Stable) : Submodule B (Form B β) where
  carrier := {r : Form B β | Q.pull (fun _ => r.toAddMonoidHom) ≤ A}
  zero_mem' := by
    change Q.pull (0 : ∀ _ : ι, (β → B) →+ B) ≤ A
    rw [pull_zero]
    exact bot_le
  add_mem' := by
    intro r z hr hz
    exact (pull_add_le Q (fun _ => r.toAddMonoidHom) (fun _ => z.toAddMonoidHom)).trans
      (sup_le hr hz)
  smul_mem' := by
    intro a r hr
    have h := pull_mono (fun _ => r.toAddMonoidHom) (hQ (fun _ => a))
    rw [pull_pull] at h
    exact h.trans hr

end

theorem jet_order {k : ℕ} (hs : s.1 ≤ b.shifts) (hk : 2*k ≤ b.n)
    (hj : j ≤ k) (g : Strip b) :
    T.jet I s j g ≤ T.jet I s k g := by
  rw [jet_ker T I hs (show 2*j ≤ b.n by omega),jet_ker T I hs hk]
  exact T.C.ker_dvd (pow_dvd_pow _ hj) _

theorem span_read (hs : s.1 ≤ b.shifts)
    (A : BProbe L I (fun _ => β → b.alphabet K))
    (S : Set (Form (b.alphabet K) β))
    (hS : ∀ r ∈ S, ∃ k, j ≤ k ∧ 2*k ≤ b.n ∧
      ((T.jet I s k g).pull T.lit).pull (fun _ => r.toAddMonoidHom) ≤ A)
    (w : Form (b.alphabet K) β) (hw : w ∈ Submodule.span (b.alphabet K) S) :
    ((T.jet I s j g).pull T.lit).pull (fun _ => w.toAddMonoidHom) ≤ A := by
  let Q := (T.jet I s j g).pull T.lit
  have hQ : Q.Stable := (T.stable_jet I s j g).pull T.literal
  let H := knownForms I Q A hQ
  have hle : Submodule.span (b.alphabet K) S ≤ H := by
    apply Submodule.span_le.mpr
    intro r hr
    obtain ⟨k,hj,hk,h⟩ := hS r hr
    exact (pull_mono _ (pull_mono T.lit (jet_order T I hs hk hj g))).trans h
  exact hle hw

end
end Erdos137.Price
#print axioms Erdos137.Price.span_read
