import ScalarFrameFeeClock

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up.Calendar
open Real (log exp)
open scoped Classical BigOperators Topology
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h ω R : ℝ} {n d G : ℕ}
    {Q' P' : Type} {n' : ℕ} {p : Q' → P' → Fin n' → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    [Fintype ι] (u : Tape K ι S t) (ys ds : List (Pass K ι p t))
    [Fintype Z] [Fintype Q] (F : Factory K Z Q n e H weight I d T J)

theorem play_size (b : Module.Basis Z ℤ (𝓞 K)) :
    size b (play u ys) ≤ size b u + increase ys b := by
  induction ys generalizing u with
  | nil => simp [play,increase]
  | cons a ys ih =>
    refine (ih (append u a)).trans ?_
    rw [show increase (a::ys) b = growth b a + increase ys b by simp [increase],← add_assoc]
    exact add_le_add (append_size b u a) le_rfl

theorem play_count :
    markerCount (play u ys) ds = markerCount u (ys ++ ds) := by
  induction ys generalizing u with
  | nil => rfl
  | cons a ys ih =>
    have h : Fintype.card (append u a).U = Fintype.card u.U + ∑ j, ∑ i, a.tiles.n j i := by
      change Fintype.card (u.U ⊕ Σ j, Σ i, Fin (a.tiles.n j i)) = _
      simp [Fintype.card_sigma]
    change markerCount (play (append u a) ys) ds = _
    rw [ih]
    simp only [markerCount,h,List.cons_append,List.map_cons,List.sum_cons,add_assoc]

theorem play_windows (h : Windows u (ys ++ ds) G) : Windows (play u ys) ds G := by
  induction ys generalizing u with
  | nil => exact h
  | cons a ys ih =>
    obtain ⟨ho,hp,hr⟩ := h
    obtain ⟨hp₁,hp₂⟩ := List.pairwise_cons.mp hp
    refine ih (append u a) ⟨?_,hp₂,fun v hv => hr v (.tail _ hv)⟩
    intro v hv
    rintro (i|⟨j,i,k⟩)
    · exact ho v (.tail _ hv) i
    · exact hp₁ v hv j i k

theorem play_limits (h : Limits u (ys ++ ds) F G ω R) : Limits (play u ys) ds F G ω R := by
  refine ⟨h.floor,h.same,h.slack,h.top,h.circuit,?_,?_,?_,?_⟩
  · refine le_trans ?_ h.steps
    rw [List.length_append,Nat.cast_add]
    exact le_add_of_nonneg_left (by positivity)
  · exact fun a ha => h.logp a (List.mem_append.mpr (.inr ha))
  · refine (add_le_add (play_size u ys F.b) le_rfl).trans ?_
    rw [add_assoc,show increase ys F.b + increase ds F.b = increase (ys++ds) F.b by
      simp [increase]]
    exact h.size
  · rw [play_count]
    exact h.count

/-- Charge any final level from the initial data and the list of passes
up to the end of that level. There is no growth premise on the current page. -/
theorem suffix_cost (hw : Windows u (ys ++ ds) G) (hl : Limits u (ys ++ ds) F G ω R)
    (ht : 0 ≤ t) (hω : 0 < ω) {ρ : ℝ} (hr : eps G * R^8 ≤ ρ) :
    mixedBudget F S (size F.b (play u ys)) (accumulated (play u ys) density)
      (accumulated (play u ys) correction) ds ≤ ρ * (n * (Fintype.card Q:ℝ) * ω) :=
  mixed_cost (play u ys) ds F (play_windows u ys ds hw) (play_limits u ys ds F hl)
    ht hω hr

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms play_size
#print axioms play_count
#print axioms play_windows
#print axioms play_limits
#print axioms suffix_cost
