import ScalarFrameCarryPureGate

namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow Jets
open scoped Classical BigOperators
noncomputable section

variable {K X Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A}
  [Finite Z] [Nonempty Z] {B : Env Z} {Q : Shadow.Stage K B} {s : ℝ}

namespace Presentation
variable {U : Read L.series (fun _ => B)}
  {Y₀ Y₁ : Type} [Finite Y₀] [Nonempty Y₀] [Finite Y₁] [Nonempty Y₁]
  {N : Env Y₀} {D : Env Y₁} {Q₁ : Shadow.Stage K N}
  {V : Read L.series (fun _ => D)} {π₀ : Z → X} {ρ : Y₁ → Y₀}

/-- Identify the ordered raw input of a tree, even after changing its auxiliary
environment. The map π₀ is fixed by the tree, before choosing a presentation. -/
def Over (p : Presentation P L s U) (π₀ : Z → X) : Prop :=
  ∀ y, π₀ (p.e y) = P.proj y

theorem start_over (L : ScaledModel v κ) (s : ℝ) (A : Env X) :
    (start L s A).Over id := fun _ => rfl

theorem product_over (p : Presentation P L s U) (q : Presentation Q₁ L s V)
    (hp : p.Over π₀) (hq : q.Over ρ) :
    ∃ (R : Shadow.Stage K (A.prod N))
      (r : Presentation R L s (U.left (fun _ => D) ⊔ V.right (fun _ => B))),
      r.Over (Prod.map π₀ ρ) ∧ R.base = P.base+Q₁.base ∧ R.err = Q₁.err+P.err := by
  obtain ⟨t,ht⟩ := Both.exists_both p.valid q.valid
  let e := t.pair.trans (p.e.prodCongr q.e)
  have hi : t.stage.env.IsIso (B.prod D) e :=
    t.iso.trans (fun I x y => and_congr (p.iso I x.1 y.1) (q.iso I x.2 y.2))
  have hr : ∀ (W : World L.series) (z : W.Val (fun _ => t.stage.Y)),
      W.Sees (t.stage.aux.read L) z →
      W.Sees (U.left (fun _ => D) ⊔ V.right (fun _ => B)) (fun i w => e (z i w)) := by
    intro W z hz
    obtain ⟨h₁,h₂⟩ := (t.seen hz.assigns).mp hz
    have hu := p.seen W _ h₁
    have hv := q.seen W _ h₂
    have h₀ : W.Assigns (fun _ => B.prod D) (fun i w => (p.e (t.pair (z i w)).1,
        q.e (t.pair (z i w)).2)) := World.assigns_prod.mpr ⟨hu.assigns,hv.assigns⟩
    exact World.sees_sup.mpr ⟨World.sees_left.mpr ⟨h₀,hu⟩,World.sees_right.mpr ⟨h₀,hv⟩⟩
  refine ⟨t.stage,⟨ht,e,hi,hr⟩,?_,t.base,t.err⟩
  intro y
  change (π₀ (p.e (t.pair y).1), ρ (q.e (t.pair y).2)) = t.stage.proj y
  refine Eq.trans ?_ (t.reconstruct y).symm
  exact Prod.ext (hp (t.pair y).1) (hq (t.pair y).2)

theorem attach_over (p : Presentation P L s U) (hp : p.Over π₀) (hq : Reusable Q L s) :
    ∃ (R : Shadow.Stage K A) (r : Presentation R L s (extendRead Q U)),
      r.Over (π₀ ∘ Q.proj) ∧ R.base = P.base+Q.base ∧ R.err = Q.err+P.err := by
  obtain ⟨q,h⟩ := hq.along p.iso.local
  have hr : ∀ (W : World L.series) (z : W.Val (fun _ => q.work.Y)),
      W.Sees ((P.join q.work).aux.read L) z →
      W.Sees (extendRead Q U) (fun i w => q.equiv (z i w)) := by
    intro W z hz
    obtain ⟨h₁,h₂⟩ := (sees_steps P q.work).mp hz
    have hu := p.seen W _ h₁
    have hv := (q.see W z hz.assigns).mp h₂
    change W.Sees (extendRead Q U) (fun i w => q.send (z i w))
    erw [extendRead,World.sees_sup,World.sees_comap (.of_forall fun _ => Q.loc)]
    refine ⟨⟨hv.assigns,?_⟩,hv⟩
    change W.Sees U (fun i w => Q.proj (q.send (z i w)))
    erw [show (fun i w => Q.proj (q.send (z i w))) =
        (fun i w => p.e (q.work.proj (z i w))) from funext fun i => funext fun w => (q.comm _).symm]
    exact hu
  refine ⟨P.join q.work,⟨p.valid.join h,q.equiv,q.iso p.iso,hr⟩,?_,
    congrArg (P.base+·) q.base,congrArg (·+P.err) q.err⟩
  intro y
  exact (congrArg π₀ (q.comm y).symm).trans (hp (q.work.proj y))

/-- Use the same input identification after installing the independent tree
on a joint environment. -/
theorem over_copy (p : Presentation P L s U) (hp : p.Over π₀)
    {f : Y₀ → X} (c : Copy P L N f) (y : c.work.Y) :
    π₀ (p.e (c.send y)) = f (c.work.proj y) :=
  (hp _).trans (c.comm y).symm

theorem over_twin (p : Presentation P L s U) (hp : p.Over π₀)
    {e : Y₀ ≃ X} (t : Twin Q₁ P L e) (y : t.q.work.Y) :
    π₀ (p.e (t.q.send y)) = e (Q₁.proj (t.q.work.proj y)) :=
  p.over_copy hp t.q y
end Presentation

namespace PureGate
variable {F : Type} [Field F] [Finite F] {n m : ℕ} {t H ℓ : ℝ} {a : Angle}
    {x : X → Fin n → F} {y : Z → Fin n → F}
    (g : Vec K m →+ (Fin (2*n) → F)) (hg : Function.Surjective g)
    (hx : A.Typed a.left x) (hy : B.Typed a.right y) (hh : 0 ≤ H) (hs : 0 ≤ ℓ)
    {X₀ X₁ : Type} [Finite X₀] [Nonempty X₀] [Finite X₁] [Nonempty X₁]
    {A₀ : Env X₀} {A₁ : Env X₁} {R₀ : Shadow.Stage K A₀} {R₁ : Shadow.Stage K A₁}
    {U : Read L.series (fun _ => A)} {V : Read L.series (fun _ => B)}
    {π₀ : X → X₀} {ρ : Z → X₁}

/-- The recursive step simultaneously retains the leaf projection, the
low-depth tree and the high-depth gate's actual error. -/
theorem realized_over (p : Presentation R₀ L s U) (q : Presentation R₁ L s V)
    (hπ₀ : p.Over π₀) (hρ : q.Over ρ)
    {ε ε' : ℝ} (ht : 0 ≤ t) (ht' : t ≤ H) (hp : 0 ≤ s) (hu : s ≤ H)
    (hl : RingTree L F U x a.left (3*t) R₀.base ε)
    (hr : RingTree L F V y a.right (3*t) R₁.base ε') :
    ∃ (R : Shadow.Stage K (A₀.prod A₁))
      (r : Presentation R L s (background (stage g hg hx hy hh hs) U V)),
      r.Over (Prod.map π₀ ρ ∘ (stage g hg hx hy hh hs).proj) ∧
      RingTree L F (background (stage g hg hx hy hh hs) U V) (readout g hg hx hy hh hs)
        a.mid t R.base (ε + ε' + fall a n F t) ∧
      R.base = R₀.base + R₁.base + (stage g hg hx hy hh hs).base ∧
      R.err = (stage g hg hx hy hh hs).err + (R₁.err + R₀.err) := by
  obtain ⟨S,w,hw,hb,he⟩ := p.product_over q hπ₀ hρ
  obtain ⟨R,r,hr',hb',he'⟩ := w.attach_over hw ((portable g hg hx hy hh hs hp hu).at_model L)
  have hbase := hb'.trans (congrArg (· + (stage g hg hx hy hh hs).base) hb)
  refine ⟨R,r,hr',?_,hbase,he'.trans (congrArg (_ + ·) he)⟩
  rw [hbase]
  exact tree g hg hx hy hh hs ht ht' hl hr
end PureGate

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

open Erdos137.Scalar.Frame.Cold.Prior.Carry
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.Presentation.start_over
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.Presentation.product_over
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.Presentation.attach_over
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.Presentation.over_copy
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.Presentation.over_twin
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.PureGate.realized_over
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.PureGate.realized
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.Presentation.product
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.Presentation.attach
