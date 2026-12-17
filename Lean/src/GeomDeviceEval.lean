import GeomDevice

/- Evaluation of the same array used at the complex places.
   The weight chart belongs to the whole group. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock.Device
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor ProbeCalculus Profile WindowPrice WindowPrice.Mux Finset Cascade MvPolynomial
open scoped Classical
variable {K X D I : Type} [Field K] [NumberField K]
  [Fintype D] [DecidableEq D] {A : Env X} {n q : ℕ}
  {c : I ↪ D} (B : Device K c n) (P : Mux K A Unit D 1) (g : Factor)
  {v : FinPlace K} {κ T : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule (P.grid g n) v κ} (R : S.Run T L)
  {w : Option (Axes c n) → ℝ} (W : Chart L w)

def value (p : Selected c n) (j : ℕ) : Lift L R.Data :=
  fun t x => eval₂Hom R.σ (W.x t.1) (B.node P g R.e x p j)

def pulse (p : Live c n q) : Lift L R.Data :=
  fun t x => eval₂Hom R.σ (W.x t.1) (B.emit P g R.e x p)

def drive (p : Live c n q) : Lift L R.Data :=
  fun _ x => R.σ (base P g R.e x p)

def stage (p : Selected c n) (j : ℕ) : Lift L R.Data :=
  if h : j < n+2 then
    B.pulse P g R W (⟨(p,⟨j,h⟩),rfl⟩ : Live c n (beginAt c p+j))
  else 0

theorem at_end (p : Selected c n) : B.value P g R W p (n+2) = Bracket.tail R p.val := by
  funext t x
  rw [value,node_tail,eval₂Hom_C]
  rfl

theorem stage_eq (p : Live c n q) :
    B.stage P g R W p.val.1 p.val.2.val = B.pulse P g R W p := by
  rcases p with ⟨⟨p,j⟩,h⟩
  change beginAt c p + j.val = q at h
  subst q
  exact dite_eq_left j.isLt

theorem pulse_eq (p : Live c n q) :
    B.pulse P g R W p = drive P g R p +
      ∑ t : Socket c n q × Bool, feed c P g t.1.val.1 t.1.val.2 R (B.twist t.2) t.2 W
        (B.side q p t) := by
  funext t x
  simp only [pulse,emit,map_add,map_sum,map_mul,eval₂Hom_C,eval₂Hom_map_hom,R.emb,Pi.add_apply,
    Finset.sum_apply,feed,atom,atomValue,localValue,drive]

theorem update (t : L.ι) (p : Live c n q) (x : R.Data t) :
    B.value P g R W p.val.1 p.val.2.val t x =
      B.stage P g R W p.val.1 p.val.2.val t x +
      ∑ k, eval₂Hom L.emb (W.x t.1) (B.wire q p k) *
        B.value P g R W k.val.1 (k.val.2.val+1) t x := by
  rw [stage_eq,value,B.advance]
  simp only [map_add,map_sum,map_mul,eval₂Hom_map_hom,R.emb,pulse,value]

end Erdos137.Relative.Multiplex.Clock.Device
#print axioms Erdos137.Relative.Multiplex.Clock.Device.update
#print axioms Erdos137.Relative.Multiplex.Clock.Device.pulse_eq
