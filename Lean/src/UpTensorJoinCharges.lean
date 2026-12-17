import UpTensorJoinSelect
import ScalarFrameFeeRaw
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Real
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar Erdos137.Price
namespace Plan
variable {top ρ : ℝ} (L : Plan K σ G n b top)
    (k : Λ → ℕ) (base : History G σ → ℝ)
variable (a : History G σ) (r : Fin G) (z : σ)

def instructions := run (fun i s ys => ys ++ L.ds i s) [] a G

theorem tape_eq : L.tape a = play L.init (L.instructions a) := by
  suffices ∀ j : ℕ, run (fun i s u => play u (L.ds i s)) L.init a j =
      play L.init (run (fun i s ys => ys ++ L.ds i s) [] a j) from this G
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,run]
    split
    · rename_i h
      cases a ⟨j,h⟩
      · exact ih
      simp only [ih]
      simp only [play,List.foldl_append]
    exact ih

theorem instructions_next (hf : Filled r.val a) :
    L.instructions (Function.update a r (some z)) = L.instructions a ++ L.ds r z :=
  run_step (fun i s ys => ys ++ L.ds i s) [] a r z hf

theorem legal_of_support {N : ℕ}
    (hn : ∀ l, ∃ i : ℕ, k l ∣ N^i)
    (hc : ∀ r z, ∀ a ∈ L.ds r z, ¬ a.v.resPrime.val ∣ N) (l : Λ) :
    legal (L.ds r z) (k l) := by
  obtain ⟨i,hi⟩ := hn l
  refine Or.inr (Nat.Coprime.of_dvd_right hi (Nat.Coprime.pow_right i ?_))
  have h := hc r z
  generalize L.ds r z = ys at h ⊢
  induction ys with
  | nil => simp [primes]
  | cons v ys ih =>
    rw [show primes (v::ys) = v.v.resPrime.val * primes ys by simp [primes]]
    exact Nat.coprime_mul_iff_left.mpr
      ⟨v.v.resPrime.property.coprime_iff_not_dvd.mpr (h _ (List.mem_cons_self ..)),
        ih fun y hy => h _ (List.mem_cons_of_mem _ hy)⟩

set_option maxHeartbeats 2000000 in
theorem charges_physical {m j N : ℕ}
    (hc : ClockOK G m j) (hω : L.ω = angular G)
    (hn : ∀ l, ∃ i : ℕ, k l ∣ N^i)
    (hp : ∀ r z, ∀ u ∈ L.ds r z, ¬ u.v.resPrime.val ∣ N)
    (hw : ∀ r a, Filled r.val a → ∀ z,
      Windows L.init (L.instructions (Function.update a r (some z))) G)
    (hl : ∀ r a, Filled r.val a → ∀ z,
      Physical L.init (L.instructions (Function.update a r (some z))) L.F G ((G:ℝ)^m))
    (hb : ∀ r a, Filled r.val a → ∀ z,
      1/(G:ℝ)^j ≤ ρ + base a - base (Function.update a r (some z))) :
    L.Charges k base ρ := by
  refine ⟨fun r z => L.legal_of_support k r z hn hp,fun r a hf z => ?_⟩
  have hw' := hw r a hf z
  have hl' := hl r a hf z
  rw [L.instructions_next a r z hf] at hw' hl'
  rw [budget,L.tape_eq,hω]
  exact (physical_cost L.init (L.instructions a) (L.ds r z) L.F hc hw' hl').trans
    (mul_le_mul_of_nonneg_right (hb r a hf z) (by have h := angular_pos G; positivity))

end Plan
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms Plan.tape_eq
#print axioms Plan.charges_physical
