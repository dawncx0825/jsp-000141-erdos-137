import GeomFilteredPort
import GeomStripLate
import GeomStripPhase
import GeomRank

/- Install the same edge potential in both the warped transition
   and the original column. Its choice depends only on the active
   slice, not on the scale T. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Cascade Prelude
open scoped Classical BigOperators
variable {D I E X : Type} [Field E] [Fintype D] [DecidableEq D]
    {A : Env X} {n q : ℕ} (c : I ↪ D) (P : Mux E A Unit D 1) (g : Factor)
    (M : ℝ)

def bias (p : Selected c n) (j : ℕ) : ℝ :=
  if hj : j < n+2 then
    Node.potential (ν c P g) M (⟨(p,⟨j,hj⟩),rfl⟩ : Live c n (beginAt c p+j))
  else 0

theorem bias_eq (p : Live c n q) :
    bias c P g M p.val.1 p.val.2.val = Node.potential (ν c P g) M p := by
  rcases p with ⟨⟨p,j⟩,h⟩
  change beginAt c p + j.val = q at h
  subst q
  exact dite_eq_left j.isLt

theorem bias_bound (hm : 0 ≤ M) (p : Selected c n) (j : ℕ) :
    0 ≤ bias c P g M p j ∧
    bias c P g M p j ≤ (Fintype.card (Selected c n) * (n+2:ℕ) : ℕ) * M := by
  unfold bias
  split
  · rename_i hj
    let t := (⟨(p,⟨j,hj⟩),rfl⟩ : Live c n (beginAt c p+j))
    refine ⟨Node.pot_nonneg _ _ hm t, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hm⟩
    have he : Node.index (ν c P g) t ≤ Fintype.card (Live c n (beginAt c p+j)) :=
      card_le_univ _
    refine he.trans ?_
    have hh := Fintype.card_subtype_le (fun p' : Selected c n × Fin (n+2) =>
      beginAt c p'.1 + p'.2.val = beginAt c p+j)
    simpa only [Fintype.card_prod,Fintype.card_fin] using hh
  · exact ⟨le_rfl,mul_nonneg (Nat.cast_nonneg _) hm⟩

variable {T u B r₀ : ℝ} {γ : Selected c n → Fin (n+1+1) → ℝ}
  (b : ∀ p, Bounds (P.grid g n) p.val (γ p) u B r₀)
  (ht : ∀ p : Selected c n, Late (P.grid g n) p.val u B T)

def profile (p : Selected c n) := ((b p).fit (ht p)).strip

def phase (q : ℕ) (hb : 0 ≤ B) (hm : M ≤ B/2 * r₀) :
    Phase (fun t : Live c n q => (profile c P g b ht t.val.1).column)
      (fun t => t.val.2) := by
  refine Strip.phase (fun t : Live c n q => profile c P g b ht t.val.1)
    (fun t => t.val.2) ((timeOffset D n q + 1)*T - B/8) M hb (fun _ _ => rfl)
    (fun s t => (post c P g s T).trans (post c P g t T).symm) ?_ (fun _ => hm)
  intro t
  exact congrArg (· - B/8) (pre c P g t T)

theorem phase_eq (hb : 0 ≤ B) (hm : M ≤ B/2 * r₀)
    (h : ∀ p, (b p).φ = bias c P g M p) :
    (phase c P g M b ht q hb hm).φ = Node.potential (ν c P g) M := by
  funext t
  change (b t.val.1).φ t.val.2.val = _
  rw [h,bias_eq]

end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.bias_bound
#print axioms Erdos137.Relative.Multiplex.Clock.phase_eq
