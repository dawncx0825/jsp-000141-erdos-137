import UpChebRealGrouped
import Mathlib.Logic.Function.Basic

namespace Erdos137.PrimeSplit.Placement
open NumberField Filter Finset Real Erdos137.Up.Calendar
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Erdos137.Scalar.Frame.Cold.Prior
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k e G D : ℕ} {p₀ : Nat.Primes}
    {C : ℝ} {p : Option (Fin (k+1)) → Nat.Primes}
    {I : Fin (k+1) → Type} [∀ j, Fintype (I j)]
    (A : ∀ j, Pattern (I j))

def volume (j : Fin (k+1)) := ∑ i, (A j).len i

abbrev AllRuns (n : Fin k → ℕ) (e : ℕ) :=
  Σ j : Fin k, Fin (n j) × Fin e

def runMap {n : Fin k → ℕ} {s : Fin (k+1)} :
    RunIndex n e s → AllRuns n e := fun r => ⟨earlier s r.1,r.2⟩

theorem runMap_injective {n : Fin k → ℕ} {s : Fin (k+1)} :
    Function.Injective (runMap (n:=n) (s:=s) (e:=e)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have he : earlier s i = earlier s j := congrArg Sigma.fst h
  have he' : (earlier s i).val = (earlier s j).val := congrArg (fun z : Fin k => z.val) he
  have hij : i = j := Fin.ext he'
  subst j
  change Sigma.mk (earlier s i) x = (Sigma.mk (earlier s i) y : AllRuns n e) at h
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj h).2)

variable (a : Allocation K C D G e p₀ (ordinary p) (volume A))

abbrev Extras := ↥(Pattern.common A).points ⊕ AllRuns a.n e

abbrev LocalSlots (s : Fin (k+1)) := Pattern.Slots (F:=RunIndex a.n e s) A s

/-- All actual pattern pieces use the same reference. The ordered list of
    fillers is indexed independently of s. -/
def anchor (s : Fin (k+1)) (t₀ : ℝ) (t : Extras A a → ℝ) : LocalSlots A a s → ℝ :=
  Sum.elim (fun i => t₀ + (A s).start i)
    (Sum.elim (fun c => t (Sum.inl c)) (fun j => t (Sum.inr (runMap j))))

def requests (s : Fin (k+1)) (b : RunIndex a.n e s → ℝ) : Extras A a → ℝ :=
  Sum.elim (fun c => (A s).landing c)
    (Function.extend runMap (fun j => ordinary p 0 + volume A s + b j) (fun _ => 0))

theorem anchor_phase (s : Fin (k+1)) (b : RunIndex a.n e s → ℝ) (t₀ : ℝ) (t : Extras A a → ℝ)
    (h₀ : Hits (ordinary p s) (eps G/10) t₀)
    (ht : ∀ r, Hits (ordinary p s) (eps G/10) (t r - requests A a s b r))
    (c : ℝ) (i : LocalSlots A a s) :
    Hits (ordinary p s) (eps G/10) ((c + anchor A a s t₀ t i) -
      (c + Pattern.locations (R:=ordinary p 0) A s b i)) := by
  rw [add_sub_add_left_eq_sub]
  rcases i with j | (c' | j)
  · change Hits _ _ ((t₀+(A s).start j) - (A s).start j)
    rwa [add_sub_cancel_right]
  · exact ht (Sum.inl c')
  · have h := ht (Sum.inr (runMap j))
    simp only [requests,Sum.elim_inr,runMap_injective.extend_apply] at h
    exact h

theorem ready {v : FinPlace K} (s : Fin (k+1)) (hv : v.resPrime = p (some s))
    (he : 0 < e) (hz : volume A 0 = 0)
    (hr : 0 < ordinary p 0) (hs : ∀ j i, (A j).start i < ordinary p 0)
    (n : ℕ) (z : Fin n ≃ LocalSlots A a s) :
    ∃ req : Extras A a → ℝ,
    ∀ (t₀ : ℝ) (t : Extras A a → ℝ),
      Hits (ordinary p s) (eps G/10) t₀ →
      (∀ r, Hits (ordinary p s) (eps G/10) (t r - req r)) →
      ∀ (c : ℝ) (W : Fin n → Band),
      (∀ i, log (W i).lo = c + anchor A a s t₀ t (z i)) →
      (∀ i, (W i).len = Pattern.lengths A hr hs s (a.width s) (z i)) →
      (∀ x : ℝ, 0 < x → ∃ (i : Fin n) (m : ℤ), (v.resPrime.val:ℝ)^m*x ∈ padded G (W i)) ∧
      (∑ i, (padded G (W i)).len) = log v.resPrime.val + n * (2*eps G) := by
  have hp : log v.resPrime.val = ordinary p s := by rw [hv]; rfl
  obtain ⟨b,hb⟩ := Pattern.coverage (v:=v) (G:=G) A hr hs s (a.width s)
    (hp.trans (a.fit s he hz)) n z
  refine ⟨requests A a s b,?_⟩
  intro t₀ t h₀ ht c W hlo hw
  apply hb c W hw
  intro i
  rw [hlo,hp]
  exact anchor_phase A a s b t₀ t h₀ ht c (z i)

theorem extra_count :
    (Fintype.card (Extras A a) : ℝ) ≤ (Pattern.common A).points.card +
      k * (((25 * (D:ℝ) + 1) * (log G)^4) * e) := by
  unfold Extras AllRuns
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_sigma,Nat.cast_add,Nat.cast_sum]
  refine add_le_add le_rfl ?_
  have he : (k:ℝ) * (((25 * (D:ℝ) + 1) * (log G)^4) * e) =
      ∑ _j : Fin k, ((25 * (D:ℝ) + 1) * (log G)^4) * e := by simp
  rw [he]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (a.size i) (by positivity)

theorem run_width (j : Fin k) (i : Fin (a.n j)) :
    0 < a.w j i ∧ a.w j i ≤ increment (ordinary p) (volume A) j/e := by
  have hpos (l : Fin (a.n j)) : 0 < a.w j l :=
    lt_of_le_of_lt (by positivity) ((a.valid j l).2.2.1.trans_le (a.valid j l).2.2.2.1)
  exact ⟨hpos i,(single_le_sum (f:=a.w j) (fun l _ => (hpos l).le)
    (mem_univ i)).trans_eq (a.total j)⟩

theorem extras_small (D e : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ {C : ℝ} {p₀ : Nat.Primes} {p : Option (Fin (k+1)) → Nat.Primes}
      (a : Allocation K C D G e p₀ (ordinary p) (volume A)),
      Fintype.card (Extras A a) ≤ G := by
  let L := ((Pattern.common A).points.card:ℝ) + k*(25*(D:ℝ)+1)*e
  filter_upwards [offer_small L 4, go.eventually (eventually_ge_atTop 1)]
    with G h hg C p₀ p a
  change 1 ≤ log G at hg
  have hb := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=4) hg)
    (Nat.cast_nonneg (α:=ℝ) (Pattern.common A).points.card)
  have he : (Fintype.card (Extras A a):ℝ) ≤ G := by
    unfold L at h
    linarith [extra_count A a]
  exact_mod_cast he

theorem table_size {U : Type} [Fintype U] (r : U → ℕ) (hr : ∀ x, r x ≤ G)
    (hU : Fintype.card U ≤ G) (hG : 2 ≤ G) :
    G*(G^2+∑ x, r x) ≤ G^4 := by
  have hl : ∑ x, r x ≤ G^2 := by
    refine (sum_le_sum (s:=univ) (fun x _ => hr x)).trans ?_
    rw [sum_const,card_univ,smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ hU
  calc
    _ ≤ G*(G^2+G^2) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) hl)
    _ = 2*G^3 := by ring
    _ ≤ G * G^3 := Nat.mul_le_mul_right _ hG
    _ = G^4 := by ring

end
end Erdos137.PrimeSplit.Placement
#print axioms Erdos137.PrimeSplit.Placement.ready
#print axioms Erdos137.PrimeSplit.Placement.extra_count
#print axioms Erdos137.PrimeSplit.Placement.extras_small
#print axioms Erdos137.PrimeSplit.Placement.table_size
