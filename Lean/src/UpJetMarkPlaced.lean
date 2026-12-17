import UpChebRealRegister
import UpJetMarkPass
import UpJetGridPast
namespace Erdos137.PrimeSplit.Placement
open NumberField Filter Finset Real Erdos137.Up.Calendar Erdos137.Up
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Erdos137.Scalar.Frame.Cold.Prior
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k e G D : ℕ} {p₀ : Nat.Primes}
    {C : ℝ} {p : Option (Fin (k+1)) → Nat.Primes}
    {I : Fin (k+1) → Type} [∀ j, Fintype (I j)]
    (A : ∀ j, Pattern (I j))
    (a : Allocation K C D G e p₀ (ordinary p) (volume A))
    (hr : 0 < ordinary p 0) (hs : ∀ j i, (A j).start i < ordinary p 0)
    (s : Fin (k+1))

theorem slot_pos (u : LocalSlots A a s) :
    0 < Pattern.lengths A hr hs s (a.width s) u := by
  rcases u with i | (c | r)
  · exact (A s).pos i
  · exact (Pattern.common A).pos (Pattern.common_lt A hr hs) c
  have h := a.valid (earlier s r.1) r.2.1
  exact (lt_of_le_of_lt (by positivity) h.2.2.1).trans_le h.2.2.2.1

def placed (c t₀ : ℝ) (t : Extras A a → ℝ) (u : LocalSlots A a s) : Band :=
  interval (c + anchor A a s t₀ t u) _ (slot_pos A a hr hs s u)

theorem placed_log (c t₀ : ℝ) (t : Extras A a → ℝ) (u : LocalSlots A a s) :
    log (placed A a hr hs s c t₀ t u).lo = c + anchor A a s t₀ t u := log_exp _

theorem placed_len (c t₀ : ℝ) (t : Extras A a → ℝ) (u : LocalSlots A a s) :
    (placed A a hr hs s c t₀ t u).len = Pattern.lengths A hr hs s (a.width s) u :=
  interval_length .. 

set_option maxHeartbeats 1200000 in
theorem placed_ready {v : FinPlace K} (hv : v.resPrime = p (some s))
    (he : 0 < e) (hz : volume A 0 = 0)
    (n : ℕ) (z : Fin n ≃ LocalSlots A a s) :
    ∃ req : Extras A a → ℝ,
    ∀ (t₀ : ℝ) (t : Extras A a → ℝ),
      Hits (ordinary p s) (eps G/10) t₀ →
      (∀ r, Hits (ordinary p s) (eps G/10) (t r - req r)) →
      ∀ c : ℝ, let W := fun i => placed A a hr hs s c t₀ t (z i)
      (∀ x : ℝ, 0 < x → ∃ (i : Fin n) (m : ℤ), (v.resPrime.val:ℝ)^m*x ∈ padded G (W i)) ∧
      (∑ i, (padded G (W i)).len) ≤ log v.resPrime.val + n * (3*eps G) := by
  obtain ⟨req,hreq⟩ := ready A a s hv he hz hr hs n z
  refine ⟨req,fun t₀ t h₀ ht c => ?_⟩
  let W := fun i => placed A a hr hs s c t₀ t (z i)
  obtain ⟨hcov,hsum⟩ := hreq t₀ t h₀ ht c W
      (fun i => placed_log ..) (fun i => placed_len ..)
  refine ⟨hcov,hsum.le.trans (add_le_add le_rfl ?_)⟩
  exact mul_le_mul_of_nonneg_left (by linarith only [eps_pos G]) (Nat.cast_nonneg _)

theorem placed_active (c t₀ : ℝ) (t : Extras A a → ℝ) (i : I s) (d : Band)
    (h₁ : (A s).start i = log d.lo) (h₂ : (A s).len i = d.len) :
    placed A a hr hs s c t₀ t (.inl i) =
      d.scale (exp c * exp t₀) (mul_pos (exp_pos _) (exp_pos _)) := by
  ext
  · rw [Band.lo_scale]
    change exp (c+(t₀+(A s).start i)) = _
    rw [h₁,exp_add,exp_add,exp_log d.pos]
    ring
  · rw [Band.hi_scale]
    change exp (c+(t₀+(A s).start i)+(A s).len i) = _
    rw [h₁,h₂,Band.len_eq,show c+(t₀+log d.lo)+(log d.hi-log d.lo) = c+(t₀+log d.hi) by ring,
      exp_add,exp_add,exp_log d.hi_pos]
    ring

end
end Erdos137.PrimeSplit.Placement
open Erdos137.PrimeSplit.Placement
#print axioms placed_ready
#print axioms placed_active
