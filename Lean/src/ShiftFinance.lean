import ShiftProbe
import ScalarActual

namespace Erdos137.Shift
open Erdos137.Scalar Erdos137.Scalar.Sink Finset Filter Topology
noncomputable section

variable {f g : ℝ → ℝ}

theorem Balanced.congr (hf : Balanced f) (h : f =ᶠ[atTop] g) : Balanced g := by
  obtain ⟨w,hw,ht⟩ := hf
  exact ⟨w,hw,ht.congr' (h.mono fun _ hh => by rw [hh])⟩

theorem Balanced.neg (hf : Balanced f) : Balanced (fun t => -f t) := by
  simpa only [neg_one_mul] using hf.mul (-1)

theorem Balanced.sub (hf : Balanced f) (hg : Balanced g) : Balanced (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Balanced.signed_mem {A : Type} {u : A → ℝ → ℝ} (hu : ∀ i, Balanced (u i))
    (hf : f ∈ signed u) : Balanced f := by
  obtain ⟨s,c,h⟩ := signed_repr u hf
  rw [show f = _ from funext h]
  exact Balanced.sum s _ (fun i _ => (hu i).mul (c i))

abbrev ErrorTerm := {f : ℝ → ℝ // Balanced f}
def err (f : ErrorTerm) : ℝ → ℝ := f.val

theorem balanced_charge {c : ℝ} (hf : Charge err f c) :
    Balanced (fun t => f t - c) :=
  Balanced.signed_mem (u:=err) (fun i => i.property) hf

theorem actual_balance {J S U : Type} [Fintype S] [Fintype J] (P : Book err J S)
    (R D : Request S J U) (m w k : ℕ) :
    Balanced (fun t => P.actual R D m w k t - P.coreBill R D w k) := by
  rw [P.actual_bill]
  exact balanced_charge (P.bill_charge R D m w k)

theorem total_upper {ι : Type*} (s : Finset ι) (v : ι → ℝ → ℝ) (c : ι → ℝ)
    (h : ∀ i ∈ s, Balanced (fun t => v i t - c i)) {ε : ℝ} (he : 0 < ε)
    {L : ℝ} : ∃ t, L ≤ t ∧ (∑ i ∈ s, v i t) ≤ (∑ i ∈ s, c i) + ε := by
  have hb := Balanced.sum s (fun i t => v i t - c i) h
  obtain ⟨t,ht,hL⟩ := ((hb.small he).and_eventually (eventually_ge_atTop L)).exists
  rw [sum_sub_distrib] at ht
  exact ⟨t,hL,by linarith⟩

end
end Erdos137.Shift
#print axioms Erdos137.Shift.actual_balance
#print axioms Erdos137.Shift.total_upper
