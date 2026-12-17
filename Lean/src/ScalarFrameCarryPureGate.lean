import ScalarFrameCarryPortable
import ScalarFrameCarryCompact
import ScalarFrameCarryLocal
import ScalarFramePriorPlace
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} 
  [Finite Z] [Nonempty Z] {B : Env Z} {Q : Shadow.Stage K B} {e : X ≃ Z}
  {s b c : ℝ}



open Jets

def fieldProjection (v : FinPlace K) (n : ℕ) : Vec K n →+ (Fin n → Local.FieldAt v) :=
  AddMonoidHom.pi fun i =>
    ((algebraMap (𝓞 K ⧸ v.asIdeal) (Local.FieldAt v)).toAddMonoidHom.comp
    (Ideal.Quotient.mk v.asIdeal).toAddMonoidHom).comp (Pi.evalAddMonoidHom _ i)

theorem field_onto (v : FinPlace K) (n : ℕ) : Function.Surjective (fieldProjection v n) := by
  intro x
  have h := v.asIdeal.bijective_algebraMap_quotient_residueField.2.comp
    (Ideal.Quotient.mk_surjective (I:=v.asIdeal))
  choose y hy using fun i => h (x i)
  exact ⟨y,funext hy⟩

namespace PureGate
variable {F : Type} [Field F] [Finite F] {n m : ℕ} {t H ℓ : ℝ} {a : Angle}
    {x : X → Fin n → F} {y : Z → Fin n → F}
    (g : Vec K m →+ (Fin (2*n) → F)) (hg : Function.Surjective g)
    (hx : A.Typed a.left x) (hy : B.Typed a.right y) (hh : 0 ≤ H) (hs : 0 ≤ ℓ)

def raw (x : X → Fin n → F) (y : Z → Fin n → F) (z : X × Z) :=
  Bundle.small g hg (convolve (x z.1) (y z.2))

omit [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] [Finite F] in
include hx hy in
theorem valid : (A.prod B).Typed (output a).I (raw g hg x y) := by
  intro u w h
  exact congrArg (Bundle.small g hg) (congrArg₂ convolve
    ((hx.mono a.left_le) h.1) ((hy.mono a.right_le) h.2))

abbrev basis (K : Type) [Field K] [NumberField K] := RingOfIntegers.basis K
def stage := place (basis K) (valid g hg hx hy) hh hs
def readout := g ∘ value (basis K) (valid g hg hx hy) hh hs

omit [Nonempty X] [Nonempty Z] in
theorem radius_bound (x : X → Fin n → F) (y : Z → Fin n → F) :
    radius (basis K) (raw g hg x y) ≤ log (Nat.card (Fin (2*n) → F)) :=
  radius_le _ _ (Real.log_nonneg (by exact_mod_cast Nat.card_pos (α:=Fin (2*n) → F)))
    (fun z => Bundle.small_bound g hg _)

omit [Finite F] in
theorem portable (hp : 0 ≤ s) (hu : s ≤ H) :
    Portable (stage g hg hx hy hh hs) s :=
  Portable.box (basis K) (valid g hg hx hy) (fun _ => radius (basis K) (raw g hg x y)) ℓ
    hh (radius_nonneg ..) hs (fun _ => radius_nonneg ..) (fun _ => le_rfl)
      (Shadow.fits (basis K) (raw g hg x y)) hp hu

omit [Finite F] in
theorem readout_typed :
    (stage g hg hx hy hh hs).env.Typed a.mid (readout g hg hx hy hh hs) :=
  (value_typed (basis K) (valid g hg hx hy) hh hs).post g

theorem fragment (L : ScaledModel v κ) (ht : t ≤ H) :
    Fragment a (stage g hg hx hy hh hs) (readout g hg hx hy hh hs) L x y t :=
  fragment_place a (basis K) (valid g hg hx hy) hh hs L g
    (fun _ => Bundle.small_eq g hg _) ht

theorem tree {U : Read L.series (fun _ => A)} {V : Read L.series (fun _ => B)}
    {β β' ε ε' : ℝ} (ht : 0 ≤ t) (ht' : t ≤ H)
    (hl : RingTree L F U x a.left (3*t) β ε) (hr : RingTree L F V y a.right (3*t) β' ε') :
    RingTree L F (background (stage g hg hx hy hh hs) U V) (readout g hg hx hy hh hs)
      a.mid t (β+β'+(stage g hg hx hy hh hs).base) (ε+ε'+fall a n F t) :=
  .gate a _ _ ht hx hy (readout_typed g hg hx hy hh hs)
    (fragment g hg hx hy hh hs L ht') hl hr
end PureGate

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} {Q : Shadow.Stage K P.env}
  [Finite Z] [Nonempty Z] {B : Env Z} {f : Z → X}
  {s b c : ℝ}



variable [Finite Y] [Nonempty Y] {N : Env Y} {g : Y → Z}

namespace Copy
variable (p : Copy P L B f) (q : Copy P L N (f ∘ g))

theorem fiber (w : q.work.Y) :
    ∃ z, p.work.proj z = g (q.work.proj w) ∧ p.send z = q.send w :=
  p.onto _ _ (q.comm w)

def lift (p : Copy P L B f) (q : Copy P L N (f ∘ g)) (hg : N.Local B g) :
    Copy p.work L N g where
  work := q.work
  send z := (p.fiber q z).choose
  comm z := (p.fiber q z).choose_spec.1.symm
  rel I z z' := by
    rw [q.rel,p.rel,(p.fiber q z).choose_spec.1,(p.fiber q z').choose_spec.1,
      (p.fiber q z).choose_spec.2,(p.fiber q z').choose_spec.2]
    exact ⟨fun h => ⟨h.1,hg h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  onto z y h := by
    obtain ⟨w,hw,he⟩ := q.onto z (p.send y) ((congrArg f h).trans (p.comm y))
    exact ⟨w,hw,p.inj _ _ ((p.fiber q w).choose_spec.1.trans ((congrArg g hw).trans h))
      ((p.fiber q w).choose_spec.2.trans he)⟩
  inj z z' h k := q.inj z z' h ((p.fiber q z).choose_spec.2.symm.trans
    ((congrArg p.send k).trans (p.fiber q z').choose_spec.2))
  base := q.base.trans p.base.symm
  err := q.err.trans p.err.symm
  see W z hz := by
    have hl : q.work.env.Local p.work.env (fun w => (p.fiber q w).choose) := by
      intro I i j h
      rw [p.rel,(p.fiber q i).choose_spec.1,(p.fiber q j).choose_spec.1,
        (p.fiber q i).choose_spec.2,(p.fiber q j).choose_spec.2]
      exact ⟨hg (q.work.loc h),q.loc h⟩
    rw [q.see W z hz,p.see W _ (hz.map (.of_forall fun _ => hl))]
    have he (w : q.work.Y) := (p.fiber q w).choose_spec.2
    simp only [he]
end Copy

/-- Base change and elevated tests at one fixed comparison model. -/
structure Reusable (P : Shadow.Stage K A) (L : ScaledModel v κ) (s : ℝ) : Prop where
  raised : Nonempty (Solid P L s (2*P.err))
  copy : ∀ {Z : Type} [Finite Z] [Nonempty Z] {B : Env Z} {f : Z → X}, B.Local A f →
    ∃ t : Copy P L B f, Nonempty (Solid t.work L s (2*t.work.err))

theorem Portable.at_model (h : Portable P s) (L : ScaledModel v κ) :
    Reusable P L s := ⟨h.raised L,h.copy L⟩

namespace Reusable
theorem along (h : Reusable P L s) (hf : B.Local A f) :
    ∃ t : Copy P L B f, Reusable t.work L s := by
  obtain ⟨p,hp⟩ := h.copy hf
  refine ⟨p,hp,?_⟩
  intro Y _ _ N g hg
  obtain ⟨q,hq⟩ := h.copy (hf.comp hg)
  exact ⟨p.lift q hg,hq⟩

theorem join (h : Reusable P L s) (k : Reusable Q L s) : Reusable (P.join Q) L s where
  raised := by
    obtain ⟨p⟩ := h.raised
    obtain ⟨q⟩ := k.raised
    exact ⟨(p.join q).allow (show _ ≤ 2*(Q.err+P.err) by linarith)⟩
  copy := by
    intro v _ _ B f hf
    obtain ⟨p,⟨x⟩⟩ := h.copy hf
    obtain ⟨q,⟨y⟩⟩ := k.copy p.loc
    exact ⟨p.join q,⟨(x.join y).allow
      (show _ ≤ 2*(q.work.err+p.work.err) by linarith)⟩⟩

theorem mount {Q' : Shadow.Stage K B} {e : X ≃ Z} (h : A.IsIso B e)
    (hp : Reusable P L s) (hq : Reusable Q' L s) :
    ∃ t : Twin P Q' L e, Nonempty (Twin.Mounted t s) := by
  obtain ⟨p,_⟩ := hp.copy (h.symm.local.comp Q'.loc)
  obtain ⟨q,⟨r⟩⟩ := hq.copy (h.local.comp P.loc)
  obtain ⟨x⟩ := hp.raised
  exact ⟨⟨p,q⟩,⟨⟨(x.join r).allow (by rw [q.err])⟩⟩⟩
end Reusable

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} 
  [Finite Z] [Nonempty Z] {B : Env Z} {Q : Shadow.Stage K B} {e : X ≃ Z}
  {s b c : ℝ}




structure Both (P : Shadow.Stage K A) (Q : Shadow.Stage K B) (L : ScaledModel v κ) where
  p : Copy P L (A.prod B) Prod.fst
  q : Copy Q L p.work.env (Prod.snd ∘ p.work.proj)

namespace Both
variable (t : Both P Q L)
def stage (t : Both P Q L) := t.p.work.join t.q.work
def read (t : Both P Q L) (z : t.q.work.Y) :=
  (t.p.send (t.q.work.proj z),t.q.send z)

theorem reconstruct (z : t.q.work.Y) :
    t.p.work.proj (t.q.work.proj z) =
      (P.proj (t.read z).1, Q.proj (t.read z).2) :=
  Prod.ext (t.p.comm _) (t.q.comm z)

theorem bijective : Function.Bijective t.read := by
  constructor
  · intro x y h
    exact t.q.inj _ _ (t.p.inj _ _
      ((t.reconstruct x).trans ((congrArg (fun u : P.Y × Q.Y => (P.proj u.1,Q.proj u.2)) h).trans
        (t.reconstruct y).symm)) (congrArg Prod.fst h)) (congrArg Prod.snd h)
  · rintro ⟨x,y⟩
    obtain ⟨w,hw,he⟩ := t.p.onto (P.proj x,Q.proj y) x rfl
    obtain ⟨z,hz,hz'⟩ := t.q.onto w y (congrArg Prod.snd hw)
    exact ⟨z,Prod.ext ((congrArg t.p.send hz).trans he) hz'⟩

def pair (t : Both P Q L) : t.q.work.Y ≃ P.Y × Q.Y := Equiv.ofBijective _ t.bijective

theorem iso : t.q.work.env.IsIso (P.env.prod Q.env) t.pair := by
  intro I x y
  rw [t.q.rel,t.p.rel,t.reconstruct,t.reconstruct]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨⟨P.loc h.1,Q.loc h.2⟩,h.1⟩,h.2⟩⟩

theorem base : t.stage.base = P.base + Q.base := congrArg₂ (· + ·) t.p.base t.q.base
theorem err : t.stage.err = Q.err + P.err := congrArg₂ (· + ·) t.q.err t.p.err

theorem seen {W : World L.series} {z : W.Val (fun _ => t.q.work.Y)}
    (hz : W.Assigns (fun _ => t.q.work.env) z) :
    W.Sees (t.stage.aux.read L) z ↔
      W.Sees (P.aux.read L) (fun i w => (t.pair (z i w)).1) ∧
      W.Sees (Q.aux.read L) (fun i w => (t.pair (z i w)).2) := by
  refine (sees_steps t.p.work t.q.work).trans ?_
  exact and_congr (t.p.see W _ (hz.map (.of_forall fun _ => t.q.work.loc))) (t.q.see W z hz)

theorem exists_both (hp : Reusable P L s) (hq : Reusable Q L s) :
    ∃ t : Both P Q L, Reusable t.stage L s := by
  obtain ⟨p,h⟩ := hp.along (show (A.prod B).Local A Prod.fst from Env.local_fst)
  obtain ⟨q,k⟩ := hq.along (Env.local_snd.comp p.work.loc)
  exact ⟨⟨p,q⟩,h.join k⟩

end Both

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} {Q : Shadow.Stage K P.env}
  [Finite Z] [Nonempty Z] {B : Env Z} {f : Z → X}
  {s b c : ℝ}



namespace Copy
variable {e : Z ≃ X} (p : Copy P L B e)

theorem bijective : Function.Bijective p.send := by
  constructor
  · intro x y h
    exact p.inj _ _ (e.injective ((p.comm x).trans ((congrArg P.proj h).trans (p.comm y).symm))) h
  · intro y
    obtain ⟨w,_,hw⟩ := p.onto (e.symm (P.proj y)) y (e.apply_symm_apply _)
    exact ⟨w,hw⟩

def equiv : p.work.Y ≃ P.Y := Equiv.ofBijective _ p.bijective

theorem iso (h : B.IsIso A e) : p.work.env.IsIso P.env p.equiv := by
  intro I x y
  rw [p.rel,h I _ _,p.comm,p.comm]
  exact ⟨And.right,fun h => ⟨P.loc h,h⟩⟩
end Copy

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} 
  [Finite Z] [Nonempty Z] {B : Env Z} {Q : Shadow.Stage K B} {e : X ≃ Z}
  {s b c : ℝ}




/-- Presentation of an auxiliary reading on an independently constructed environment. -/
structure Presentation (P : Shadow.Stage K A) (L : ScaledModel v κ) (s : ℝ)
    (U : Read L.series (fun _ => B)) where
  valid : Reusable P L s
  e : P.Y ≃ Z
  iso : P.env.IsIso B e
  seen : ∀ (W : World L.series) (z : W.Val (fun _ => P.Y)),
      W.Sees (P.aux.read L) z → W.Sees U (fun i w => e (z i w))

namespace Presentation
variable {U : Read L.series (fun _ => B)}
  {Y₀ Y₁ : Type} [Finite Y₀] [Nonempty Y₀] [Finite Y₁] [Nonempty Y₁]
  {N : Env Y₀} {D : Env Y₁} {Q₁ : Shadow.Stage K N}
  {V : Read L.series (fun _ => D)}

def start (L : ScaledModel v κ) (s : ℝ) (A : Env X) :
    Presentation (Shadow.Stage.start K A) L s (⊥ : Read L.series (fun _ => A)) where
  valid := (Portable.start K A s).at_model L
  e := Equiv.refl _
  iso _ _ _ := Iff.rfl
  seen _ _ hz := World.sees_bot.mpr hz.assigns

theorem product (p : Presentation P L s U) (q : Presentation Q₁ L s V) :
    ∃ R : Shadow.Stage K (A.prod N),
      Nonempty (Presentation R L s (U.left (fun _ => D) ⊔ V.right (fun _ => B))) ∧
      R.base = P.base+Q₁.base ∧ R.err = Q₁.err+P.err := by
  obtain ⟨t,ht⟩ := Both.exists_both p.valid q.valid
  refine ⟨t.stage,⟨⟨ht,t.pair.trans (p.e.prodCongr q.e),?_,?_⟩⟩,t.base,t.err⟩
  · exact t.iso.trans (fun I x y => and_congr (p.iso I x.1 y.1) (q.iso I x.2 y.2))
  intro W z hz
  obtain ⟨hp,hq⟩ := (t.seen hz.assigns).mp hz
  have h₁ := p.seen W _ hp
  have h₂ := q.seen W _ hq
  have h₀ : W.Assigns (fun _ => B.prod D) (fun i w => (p.e (t.pair (z i w)).1,
      q.e (t.pair (z i w)).2)) := World.assigns_prod.mpr ⟨h₁.assigns,h₂.assigns⟩
  exact World.sees_sup.mpr ⟨World.sees_left.mpr ⟨h₀,h₁⟩,World.sees_right.mpr ⟨h₀,h₂⟩⟩

theorem attach (p : Presentation P L s U) (hq : Reusable Q L s) :
    ∃ R : Shadow.Stage K A, Nonempty (Presentation R L s (extendRead Q U)) ∧
      R.base = P.base+Q.base ∧ R.err = Q.err+P.err := by
  obtain ⟨q,h⟩ := hq.along p.iso.local
  refine ⟨P.join q.work,⟨⟨p.valid.join h,q.equiv,q.iso p.iso,?_⟩⟩,
    congrArg (P.base+·) q.base,congrArg (·+P.err) q.err⟩
  intro W z hz
  obtain ⟨hp,hq⟩ := (sees_steps P q.work).mp hz
  have h₁ := p.seen W _ hp
  have h₂ := (q.see W z hz.assigns).mp hq
  erw [extendRead,World.sees_sup,World.sees_comap (.of_forall fun _ => Q.loc)]
  refine ⟨⟨h₂.assigns,?_⟩,h₂⟩
  change W.Sees U (fun i w => Q.proj (q.send (z i w)))
  erw [show (fun i w => Q.proj (q.send (z i w))) =
      (fun i w => p.e (q.work.proj (z i w))) from funext fun i => funext fun w => (q.comm _).symm]
  exact h₁
end Presentation

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} 
  [Finite Z] [Nonempty Z] {B : Env Z} {Q : Shadow.Stage K B} {e : X ≃ Z}
  {s b c : ℝ}



open Jets
namespace PureGate
variable {F : Type} [Field F] [Finite F] {n m : ℕ} {t H ℓ : ℝ} {a : Angle}
    {x : X → Fin n → F} {y : Z → Fin n → F}
    (g : Vec K m →+ (Fin (2*n) → F)) (hg : Function.Surjective g)
    (hx : A.Typed a.left x) (hy : B.Typed a.right y) (hh : 0 ≤ H) (hs : 0 ≤ ℓ)
    {X₀ X₁ : Type} [Finite X₀] [Nonempty X₀] [Finite X₁] [Nonempty X₁]
    {A₀ : Env X₀} {A₁ : Env X₁} {R₀ : Shadow.Stage K A₀} {R₁ : Shadow.Stage K A₁}
    {U : Read L.series (fun _ => A)} {V : Read L.series (fun _ => B)}

theorem realized (p : Presentation R₀ L s U) (q : Presentation R₁ L s V)
    {ε ε' : ℝ} (ht : 0 ≤ t) (ht' : t ≤ H) (hp : 0 ≤ s) (hu : s ≤ H)
    (hl : RingTree L F U x a.left (3*t) R₀.base ε)
    (hr : RingTree L F V y a.right (3*t) R₁.base ε') :
    ∃ R : Shadow.Stage K (A₀.prod A₁),
      Nonempty (Presentation R L s (background (stage g hg hx hy hh hs) U V)) ∧
      RingTree L F (background (stage g hg hx hy hh hs) U V) (readout g hg hx hy hh hs)
        a.mid t R.base (ε + ε' + fall a n F t) ∧
      R.err = (stage g hg hx hy hh hs).err + (R₁.err + R₀.err) := by
  obtain ⟨S,⟨w⟩,hb,he⟩ := p.product q
  obtain ⟨R,hR,hb',he'⟩ := w.attach ((portable g hg hx hy hh hs hp hu).at_model L)
  refine ⟨R,hR,?_,he'.trans (congrArg (_ + ·) he)⟩
  rw [hb',hb]
  exact tree g hg hx hy hh hs ht ht' hl hr
end PureGate

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
