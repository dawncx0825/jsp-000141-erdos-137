import ScalarFrameOutputTape

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open scoped Classical BigOperators
noncomputable section

variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}

def primes (ds : List (Pass K ι p t)) := (ds.map fun a => a.v.resPrime.val).prod

def legal (ds : List (Pass K ι p t)) (m : ℕ) := m = 0 ∨ (primes ds).Coprime m

theorem legal_cons {a : Pass K ι p t} {ds : List (Pass K ι p t)} {m : ℕ} :
    legal (a::ds) m ↔ (m = 0 ∨ ¬ a.v.resPrime.val ∣ m) ∧ legal ds m := by
  simp only [legal,primes,List.map_cons,List.prod_cons,Nat.coprime_mul_iff_left,
    a.v.resPrime.property.coprime_iff_not_dvd]
  tauto

variable [Fintype ι] (u : Tape K ι S t) (ds : List (Pass K ι p t))

def play : Tape K ι S t := ds.foldl append u

variable [Fintype Z] [Fintype Q] (F : Factory K Z Q n e H weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)

def total (F : Factory K Z Q n e H weight I d T J) :
    Tape K ι S t → List (Pass K ι p t) → ℝ
  | _, [] => 0
  | x, a::as => bill x a F + total F (append x a) as

variable [Profiles] [Nonempty Q] [NeZero n]
    (B : WindowPrice.System K) (ht : 0 ≤ t)
    (hu : ∀ q, h ≤ levelTop (H q) d)
    (hv : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t)

include ht hu hv in
theorem route {R : Type} (r : R → Query K (Q → Vec K n) J)
    (hm : ∀ j, legal ds (r j).m) (hr : ∀ j, (r j).t ≤ h) :
    Route B r (current u F hs) (current (play u ds) F hs) (total F u ds) := by
  induction ds generalizing u with
  | nil =>
    rw [total]
    exact Route.start _
  | cons a ds ih =>
    rw [total]
    have hj := advance u a F hs r B ht hu hv (fun j => (legal_cons.mp (hm j)).1) hr
    exact hj.join (ih (append u a) (fun j => (legal_cons.mp (hm j)).2))

include ht hu hv in
theorem level [IsGalois ℚ K] (lower : Lower K)
    {R : Type} [Fintype R] (r : R → Query K (Q → Vec K n) J)
    (hm : ∀ j, legal ds (r j).m) (hr : ∀ j, (r j).t ≤ h) :
    (current u F hs).net B r ≤ (current (play u ds) F hs).net B r + total F u ds :=
  (route u ds F hs B ht hu hv r hm hr).level lower

/- Compose the same list with an independently built initial fleet.
After this step all circuits are rebuilt by F.run. -/
set_option maxHeartbeats 1800000 in
include ht hu hv in
theorem launch_route {R : Type} (r : R → Query K (Q → Vec K n) J)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (f : ι → X → 𝓞 K)
    (hf : ∀ j, A.Typed (S j) (f j))
    (F₀ : Fleet A (Alphabet.before f p) e H weight I d T J univ)
    (hrob : Robust F₀.work) (hver : Verified F₀ F.D)
    (a : Pass K ι p t) (hm : ∀ j, legal (a::ds) (r j).m) (hr : ∀ j, (r j).t ≤ h) :
    Route B r (page F₀ 0 0) (current (play (blank f hf t) (a::ds)) F hs)
      (F₀.work.err + spill (S:=S) a + total F (append (blank f hf t) a) ds) := by
  have hj := Alphabet.launch a.s S f hf a.tiles p a.m r F hs F₀ hrob hver B
    a.pos a.unit ht hu a.common hv (fun j => (legal_cons.mp (hm j)).1) hr
    (gap a) (fun j i => by unfold gap; linarith)
  exact Route.join ⟨_,hj,le_rfl⟩ (route (append (blank f hf t) a) ds F hs B
    ht hu hv r (fun j => (legal_cons.mp (hm j)).2) hr)

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms route
#print axioms level
#print axioms launch_route
