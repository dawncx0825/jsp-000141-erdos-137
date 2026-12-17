import GeomPosted
import GeomBudget
import GeomShiftOrdinary

/- One signal packet collects all the paths through that signal, over
   every sheet, even when their initial times differ. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Joint Real NumberField Filter
open scoped Classical BigOperators
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Plan E A) {n : ℕ}

abbrev Mark := Σ j : Fin G.count, Fin (G.group j).d
abbrev Strand (D : Type) (n : ℕ) := Σ i : D, Fiber n (Sum.inl i : D ⊕ G.Col)
abbrev Paths (D : Type) (n : ℕ) := Clock.Path (D ⊕ G.Col) n

def pin (D : Type) (m : Mark G) : Fin (G.group m.1).J.N ↪ D ⊕ G.Col where
  toFun j := .inr ⟨m.1,m.2,j⟩
  inj' := by intro i j h; simpa using h

def colour : Paths G D n → Strand G D n ⊕ Mark G
  | ⟨.inl i,x⟩ => .inl ⟨i,x⟩
  | ⟨.inr ⟨j,i,_⟩,_⟩ => .inr ⟨j,i⟩

def path (s : Strand G D n) : Paths G D n := ⟨.inl s.1,s.2⟩

def members (D : Type) (n : ℕ) : Strand G D n ⊕ Mark G → Type :=
  Sum.elim (fun _ => Unit) (fun m => Clock.Selected (pin G D m) n)

def project (a : Strand G D n ⊕ Mark G) : members G D n a → Paths G D n :=
  match a with
  | .inl i => fun _ => path G i
  | .inr _ => fun p => p.val

theorem colour_project (a : Strand G D n ⊕ Mark G) (i : members G D n a) :
    colour G (project G a i) = a := by
  cases a with
  | inl s => rfl
  | inr m =>
    change Clock.Selected (pin G D m) n at i
    rcases i with ⟨⟨j,x⟩,k,hk⟩
    change pin G D m k = j at hk
    subst j
    rfl

def partition (D : Type) (n : ℕ) : (Σ a, members G D n a) ≃ Paths G D n :=
  Equiv.ofBijective (fun p => project G p.1 p.2) (by
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ (h : project G a i = project G b j)
      have hab := (colour_project G a i).symm.trans ((congrArg (colour G) h).trans
        (colour_project G b j))
      subst b
      apply congrArg (Sigma.mk a)
      cases a with
      | inl s => exact @Subsingleton.elim Unit _ i j
      | inr m => exact Subtype.ext h
    · rintro ⟨i,x⟩
      rcases i with i|⟨j,i,k⟩
      · exact ⟨⟨.inl ⟨i,x⟩,()⟩,rfl⟩
      · exact ⟨⟨.inr ⟨j,i⟩,(⟨⟨.inr ⟨j,i,k⟩,x⟩,k,rfl⟩ :
          Clock.Selected (pin G D ⟨j,i⟩) n)⟩,rfl⟩)

variable [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1) (g : Factor)

abbrev selectedFintype {I J : Type} [Fintype J] [DecidableEq J] (f : I ↪ J) (n : ℕ) :
    Fintype (Clock.Selected f n) := inferInstance

instance finite_selected (m : Mark G) : Fintype (Clock.Selected (pin G D m) n) :=
  selectedFintype (pin G D m) n

instance finite_members (a : Strand G D n ⊕ Mark G) : Fintype (members G D n a) := by
  cases a with
  | inl s => exact inferInstanceAs (Fintype Unit)
  | inr m => exact inferInstanceAs (Fintype (Clock.Selected (pin G D m) n))

def routing (n : ℕ) : Routing ((G.mux P).grid g n) :=
  combine _ fun p => Sum.elim (fun _ => Multiplex.split _) (fun _ => Prelude.route _) p.1

variable [Finite X] [Nonempty X] (U : Joint.Common E)
  {κ T C u ε : ℝ} {ρ : InfinitePlace E → Routing.Radii ((G.mux P).grid g n)}
  {R : Routing ((G.mux P).grid g n)} (Q : R.Batch κ T C u ρ)

def Shifted := ∀ (v : InfinitePlace E) (s : Strand G D n), ∀ᶠ b in atTop,
  ∃ a, ∀ x, (Q.inputs b v).P (path G s) x = R.ordinary T b (path G s) x + a

def Packets (e : Mark G → ℝ) :=
  ∀ v (ho : (Routing.schedule U ((G.mux P).grid g n) κ (ρ v)).OK T) (m : Mark G),
    Bracket.Packet (Routing.run U R (Q.suitable U v) ho)
      (Routing.output U R (Q.suitable U v) ho)
      (fun i : Clock.Selected (pin G D m) n => i.val) (e m)

set_option maxHeartbeats 800000 in
theorem charges (hs : Shifted G P g Q) (e : Mark G → ℝ)
    (he : ∑ m, e m ≤ ε/12) (hp : Packets G P g U Q e) : Q.Charges U ε := by
  intro v ho
  refine Bracket.collect _ (partition G D n) (Sum.elim (fun _ => 0) e) ?_ ?_
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add] using he
  · rintro (s|m)
    · exact Routing.center_reading U R (Q.suitable U v) ho (path G s) (hs v s)
    · exact hp v ho m

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.partition
#print axioms Erdos137.Relative.Multiplex.Gather.charges

