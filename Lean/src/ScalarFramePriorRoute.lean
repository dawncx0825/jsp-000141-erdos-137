import ScalarFramePriorFactory
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets Profile
open scoped Classical BigOperators
noncomputable section
variable {K Q X P Z : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype Z] [Fintype Q] {A : Env X}
  {n d : ℕ} {J : Sector} {weight : P → ℝ} {I : P → Fin n → Sector}
  {T : Finset P} {H : Q → ℝ} {e ℓ ht : ℝ}
  {x : Q → P → X → Vec K n}


variable {R : Type} [Fintype R] {B : WindowPrice.System K}
    {r : R → Query K (Q → Vec K n) J} {p q z : Page K Q n J} {a b : ℝ}

def Route (B : WindowPrice.System K) (r : R → Query K (Q → Vec K n) J)
    (p q : Page K Q n J) (a : ℝ) :=
  ∃ δ, Journey B r p q δ ∧ δ ≤ a

namespace Route
section
omit [Fintype R]

theorem start (p : Page K Q n J) : Route B r p p 0 := ⟨0,.start p,le_rfl⟩

theorem mono (h : Route B r p q a) (hh : a ≤ b) : Route B r p q b := by
  obtain ⟨δ,hδ,h'⟩ := h
  exact ⟨δ,hδ,h'.trans hh⟩

theorem join (h₁ : Route B r p q a) (h₂ : Route B r q z b) : Route B r p z (a+b) := by
  obtain ⟨δ,hδ,h⟩ := h₁
  obtain ⟨ε,hε,h'⟩ := h₂
  exact ⟨δ+ε,.join hδ hε,add_le_add h h'⟩

theorem chain (u : ℕ → Page K Q n J) (fee : ℕ → ℝ) (N : ℕ)
    (h : ∀ i < N, Route B r (u i) (u (i+1)) (fee i)) :
    Route B r (u 0) (u N) (∑ i ∈ range N, fee i) := by
  induction N with
  | zero => simpa using (start (B:=B) (r:=r) (u 0))
  | succ N ih =>
    rw [sum_range_succ]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).join (h N (Nat.lt_succ_self _))

theorem uniform (u : ℕ → Page K Q n J) (N : ℕ)
    (h : ∀ i < N, Route B r (u i) (u (i+1)) a) :
    Route B r (u 0) (u N) (N*a) := by
  simpa using chain (B:=B) (r:=r) u (fun _ => a) N h

end
theorem level [Profiles] [IsGalois ℚ K] (lower : Lower K) (h : Route B r p q a) :
    p.net B r ≤ q.net B r + a := by
  obtain ⟨δ,hδ,h⟩ := h
  exact (hδ.level lower).trans (by gcongr)

variable {Z' : Type} [Finite Z'] [AddCommGroup Z'] {m : ℕ} [NeZero m]
    {u t : ℝ}

theorem full [Profiles] [IsGalois ℚ K] (lower : Lower K) (h : Route B r p q a)
    (f : (Q → Vec K n) → Z') (φ : Z' →+ (Q × Fin n → ModO K m))
    (hp : Function.Surjective φ) (he : ∀ z i, φ (f z) i = modO m (flat z i))
    (hd : u ≤ t) (hc : Coded f r t)
    (h₀ : J.mass*t*Real.log (Nat.card Z') ≤ p.net B r + b) :
    J.mass * (u * Real.log (Nat.card Z') +
      (t-u) * (Fintype.card Q*n*Module.finrank ℚ K * Real.log m)) ≤
      q.calibration B m u t + b + a := by
  obtain ⟨δ,hδ,h⟩ := h
  exact (hδ.full lower f φ hp he hd hc h₀).trans (by gcongr)

end Route

end
end Erdos137.Scalar.Frame.Cold.Prior
