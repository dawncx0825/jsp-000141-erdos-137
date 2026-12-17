import GeomWeightTrial
import GeomFreqGrowth
import GeomLiveLift

/- All the moving coordinates of a packet can use the same
   polynomial ring. Only edges after the prelude are variables of
   this ring. The same score bound holds for every active slice. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Cascade Filter
open scoped Classical BigOperators

namespace Clock
open Prelude
variable {I D E X : Type} [Field E] [Fintype D] [DecidableEq D]
    {A : Env X} (c : I ↪ D) (P : Mux E A Unit D 1) (g : Factor)
    (n : ℕ) (u B r₀ M : ℝ)

abbrev Axes (n : ℕ) := Selected c n × Fin (n+2)

theorem universal (hm : 0 ≤ M) :
    ∀ᶠ T : ℝ in atTop, ∀ (γ : Selected c n → Fin (n+1+1) → ℝ)
      (fit : ∀ p, Fit (P.grid g n) p.val (γ p) T u B r₀)
      (w : Axes c n → ℝ),
      (∀ p j, w (p,j) = Cascade.D (fit p).strip.column (j.val+1)) →
      ∀ q : ℕ, Layer.Order.Weights (ν c P g) w (fun t : Live c n q => t.val) M := by
  let freq (t : Axes c n) := (bandAt ((P.grid g n).base t.1.val) t.2.val).lo
  let C (t : Axes c n) := drift (P.grid g n) t.1.val + B*r₀
  have he := separate freq C (fun i => (bandAt _ _).pos) (Node.allowance (Axes c n) M)
  have hs : ∀ᶠ T : ℝ in atTop, ∀ p : Selected c n, 2*(P.grid g n).start p.val ≤ T :=
    eventually_all.mpr fun p => eventually_ge_atTop _
  filter_upwards [he,hs] with T h ht
  intro γ fit w hd q
  obtain ⟨hl,hi⟩ := h w (by
    rintro ⟨p,j⟩
    rw [hd]
    exact measured (fit p) (ht p) j)
  have hcard : Fintype.card (Live c n q) ≤ Fintype.card (Axes c n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hh : Node.allowance (Live c n q) M ≤ Node.allowance (Axes c n) M :=
    mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hcard) le_rfl) hm
  exact ⟨fun i => hm.trans ((Node.allow M hm).trans (hl i)),hm,
    fun i => hh.trans (hl i.val),
    fun i j hij => (add_le_add le_rfl hh).trans (hi i.val j.val hij)⟩

end Clock

namespace Gather
open Clock
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) (U : Joint.Common E) {κ M T B u r₀ ε : ℝ} {n : ℕ} (m : Mark G)
  (C : ℝ) (ρ : Routing.Radii ((G.mux P).grid g n))

def cursor (p : Selected (pin G D m) n) : Fin (n+3) ≃ (routing G P g n).ι p.val := by
  rcases p with ⟨⟨i,f⟩,hp⟩
  rcases i with i|i
  · exfalso
    obtain ⟨j,hj⟩ := hp
    cases hj
  · exact Equiv.refl _

def score (κ T : ℝ) (p : Selected (pin G D m) n) (j : Fin (n+3)) :=
  (routing G P g n).weight T p.val (cursor G P g m p j) +
    κ * adjust G P g C ρ p.val (cursor G P g m p j)

theorem inc_linear (κ : ℝ) (x : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    increment (κ • x) j = κ * increment x j := by
  cases j using Fin.cases <;> simp [increment,mul_sub]

theorem cold_gamma (κ : ℝ) (p : Paths G D n) :
    (Routing.schedule U ((G.mux P).grid g n) κ ρ).γ p = Routing.cumulative κ ρ p := by
  funext j
  simp [Mux.Schedule.γ,Routing.schedule]

theorem score_eq (hM : 0 ≤ M)
    (h : (setup G P g U hM m ρ κ C).Ready ε u B r₀ T)
    (p : Selected (pin G D m) n) (j : Fin (n+3)) :
    score G P g m C ρ κ T p j =
      Cascade.D (((setup G P g U hM m ρ κ C).build h).col p) j.val := by
  rw [Bracket.Blueprint.edge,cold_gamma]
  rcases p with ⟨⟨i,f⟩,k,hk⟩
  change pin G D m k = i at hk
  subst i
  let p : Paths G D n := ⟨pin G D m k,f⟩
  let z := fun a => ∑ b ∈ Iic a, ρ p b
  change (Prelude.route ((G.mux P).grid g n)).weight T p j + κ * increment (prepend C z) j =
    (Prelude.route ((G.mux P).grid g n)).weight T p j + increment (prepend (κ*C) (Routing.cumulative κ ρ p)) j
  have he : prepend (κ*C) (Routing.cumulative κ ρ p) = κ • prepend C z := by
    funext a
    cases a using Fin.cases <;> simp [prepend,Routing.cumulative,z,mul_sum]
  rw [he,inc_linear]

end Gather
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Clock.universal
#print axioms Erdos137.Relative.Multiplex.Gather.score_eq
