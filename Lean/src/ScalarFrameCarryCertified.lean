import ScalarFrameCarryRaised
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} {Q : Shadow.Stage K P.env}
  {s b c : ℝ}



open SectorTap
namespace Raised
variable {J S : Type} [Fintype J] [Finite S] {C : Cut} {f : X → J → 𝓞 K}
  (a : Module.Basis S ℤ (𝓞 K)) (hf : A.Typed C.I f) (r : J → ℝ) (ℓ : ℝ)
  {H R : ℝ} (L : ScaledModel v κ)

theorem box_seen (hH : 0 ≤ H) (hs : 0 ≤ s) {W : World L.series}
    {z : W.Val (fun _ => X × Fresh r ℓ S)}
    (hz : W.Assigns (fun _ => ambient r ℓ A C S) z) :
    (W.shift (-up s)).Sees ((tests a hf r ℓ H).read L) z ↔
      W.At (up s) (fun i w => (z i w).1) ∧ W.Sees ((tests a hf r ℓ (H+s)).read L) z := by
  rw [Shadow.see,World.assigns_shift_iff hz,neg_neg]
  constructor
  · exact fun h => ⟨h.1.map (fun _ => Prod.fst),(Shadow.see ..).mpr
      ⟨hz,fun j => (World.shift_hasTapMod hs).mp (h.2 j) |>.2⟩⟩
  rintro ⟨h,hz'⟩
  have hh := (Shadow.see ..).mp hz'
  have hm : W.Sees ((tests a hf r ℓ s).read L) z :=
    (Shadow.see ..).mpr ⟨hz,fun j => (hh.2 j).mono (by linarith)⟩
  have hc := (Read.le_iff.mp (Shadow.recover (H:=s) a hf r ℓ L)) W z
    (World.sees_sup.mpr ⟨hm,World.sees_left.mpr
      ⟨hz,World.sees_tap.mpr ⟨(World.assigns_prod.mp hz).1,h.map (fun _ => f)⟩⟩⟩)
  have hat : W.At (up s) z := h.pair (World.sees_tap.mp (World.sees_right.mp hc).2).2
  exact ⟨hat,fun j => (World.shift_hasTapMod hs).mpr
    ⟨hat.map (fun _ => raw a r ℓ f j),hh.2 j⟩⟩

def box (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(a.equivFun (f x j) i : ℝ)| ≤ Real.exp (r j)) (hs : 0 ≤ s) :
    Raised (Shadow.Stage.box a hf r ℓ hH hR hℓ hr hub hx) L s
      (overhead C (Nat.card (J × S)) (H+s) R ℓ) where
  p := ⟨Fresh r ℓ S,Env.atom C.J _, Equiv.refl _,fun _ _ _ => Iff.rfl,fun _ => rfl⟩
  rows := Rows.atom C.J _
  env := Env.ext fun _ _ _ => Rows.atom_rel
  U := (tests a hf r ℓ (H+s)).read L
  pay := by
    have hu := Shadow.cheap a hf r ℓ L (add_nonneg hH hs) hR hℓ hr hub hx
    have hh : charge (Rows.atom C.J (Fresh r ℓ S)) (fun _ => s) =
        seed r ℓ C S s := by
      change (∑ _i : Unit, C.J.mass * s * log (Nat.card (Fresh r ℓ S))) = _
      simp [seed]
    erw [hh]
    exact hu.weaken (Asymptotic.const_le.mpr
      (show _ ≤ seed r ℓ C S s + (seed r ℓ C S H + _) by unfold seed; exact le_of_eq (by ring)))
  see W z hz := box_seen a hf r ℓ L hH hs hz
end Raised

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




/-- Base change of a circuit along a local map of input letters. -/
structure Copy (P : Shadow.Stage K A) (L : ScaledModel v κ) (B : Env Z) (f : Z → X) where
  work : Shadow.Stage K B
  send : work.Y → P.Y
  comm : ∀ z, f (work.proj z) = P.proj (send z)
  rel : ∀ I z z', work.env.rel I z z' ↔
    B.rel I (work.proj z) (work.proj z') ∧ P.env.rel I (send z) (send z')
  onto : ∀ z y, f z = P.proj y → ∃ w, work.proj w = z ∧ send w = y
  inj : ∀ z z', work.proj z = work.proj z' → send z = send z' → z = z'
  base : work.base = P.base
  err : work.err = P.err
  see : ∀ (W : World L.series) (z : W.Val (fun _ => work.Y)), W.Assigns (fun _ => work.env) z →
    (W.Sees (work.aux.read L) z ↔ W.Sees (P.aux.read L) (fun i w => send (z i w)))

namespace Copy
variable (p : Copy P L B f) (q : Copy Q L p.work.env p.send)
theorem loc : p.work.env.Local P.env p.send :=
  fun I x y h => ((p.rel I x y).mp h).2

def start (K : Type) [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) (hf : B.Local A f) : Copy (Shadow.Stage.start K A) L B f where
  work := Shadow.Stage.start K B
  send := f
  comm _ := rfl
  rel _ _ _ := ⟨fun h => ⟨h,hf h⟩,And.left⟩
  onto z _ h := ⟨z,rfl,h⟩
  inj _ _ h _ := h
  base := rfl
  err := rfl
  see W z hz := by
    change W.Sees ((0 : Test K B).read L) z ↔ W.Sees ((0 : Test K A).read L) _
    erw [Test.read_zero,Test.read_zero,World.sees_bot,World.sees_bot]
    exact iff_of_true hz (hz.map (.of_forall fun _ => hf))

def join (p : Copy P L B f) (q : Copy Q L p.work.env p.send) : Copy (P.join Q) L B f where
  work := p.work.join q.work
  send := q.send
  comm z := (p.comm _).trans (congrArg P.proj (q.comm z))
  rel I z z' := by
    refine (q.rel I z z').trans ?_
    erw [p.rel,q.comm,q.comm]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Q.loc h.2⟩,h.2⟩⟩
  onto z y h := by
    obtain ⟨w,h₁,h₂⟩ := p.onto z (Q.proj y) h
    obtain ⟨t,h₃,h₄⟩ := q.onto w y h₂
    exact ⟨t,(congrArg p.work.proj h₃).trans h₁,h₄⟩
  inj z z' h k := q.inj _ _ (p.inj _ _ h
    ((q.comm z).trans ((congrArg Q.proj k).trans (q.comm z').symm))) k
  base := congrArg₂ (· + ·) p.base q.base
  err := congrArg₂ (· + ·) q.err p.err
  see W z hz := by
    change W.Sees ((p.work.aux.pull q.work.loc + q.work.aux).read L) z ↔
      W.Sees ((P.aux.pull Q.loc + Q.aux).read L) (fun i w => q.send (z i w))
    erw [Test.read_add,Test.read_pull,World.sees_sup,World.sees_comap
      (.of_forall fun _ => q.work.loc),Test.read_add,Test.read_pull,World.sees_sup,
      World.sees_comap (.of_forall fun _ => Q.loc),q.see W z hz,p.see W _
        (hz.map (.of_forall fun _ => q.work.loc))]
    have he : (fun i w => p.send (q.work.proj (z i w))) =
        (fun i w => Q.proj (q.send (z i w))) := funext fun i => funext fun w => q.comm _
    erw [he]
    exact and_congr (and_congr (iff_of_true hz (hz.map (.of_forall fun _ => q.loc))) Iff.rfl)
      Iff.rfl

variable {J S : Type} [Fintype J] [Finite S] {C : Cut} {g : X → J → 𝓞 K}
  (a : Module.Basis S ℤ (𝓞 K)) (hg : A.Typed C.I g) (r : J → ℝ) (ℓ : ℝ)
  {H R : ℝ} (L : ScaledModel v κ)

theorem box_map (H : ℝ) (hf : B.Local A f) {W : World L.series}
    {z : W.Val (fun _ => Z × Fresh r ℓ S)}
    (hz : W.Assigns (fun _ => ambient r ℓ B C S) z) :
    W.Sees ((tests a (hg.comp hf) r ℓ H).read L) z ↔
      W.Sees ((tests a hg r ℓ H).read L) (fun i w => (f (z i w).1,(z i w).2)) := by
  rw [Shadow.see,Shadow.see]
  have hl : (ambient r ℓ B C S).Local (ambient r ℓ A C S) (fun u => (f u.1,u.2)) :=
    fun _ _ _ h => ⟨hf h.1,h.2⟩
  exact and_congr (iff_of_true hz (hz.map (.of_forall fun _ => hl))) Iff.rfl

set_option maxHeartbeats 500000 in
def box (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(a.equivFun (g x j) i : ℝ)| ≤ Real.exp (r j)) (hf : B.Local A f) :
    Copy (Shadow.Stage.box a hg r ℓ hH hR hℓ hr hub hx) L B f where
  work := Shadow.Stage.box a (hg.comp hf) r ℓ hH hR hℓ hr hub (fun z => hx (f z))
  send w := (f w.1,w.2)
  comm _ := rfl
  rel _ _ _ := ⟨fun h => ⟨h.1,hf h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  onto z y h := ⟨(z,y.2),rfl,Prod.ext h rfl⟩
  inj _ _ h k := Prod.ext h (congrArg (@Prod.snd X (Fresh r ℓ S)) k)
  base := rfl
  err := rfl
  see _ _ hz := box_map a hg r ℓ L H hf hz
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




structure Twin (P : Shadow.Stage K A) (Q : Shadow.Stage K B)
    (L : ScaledModel v κ) (e : X ≃ Z) where
  p : Copy P L Q.env (e.symm ∘ Q.proj)
  q : Copy Q L P.env (e ∘ P.proj)

namespace Twin
variable (t : Twin P Q L e)

theorem onto (z : t.q.work.Y) :
    ∃ w, t.p.work.proj w = t.q.send z ∧ t.p.send w = t.q.work.proj z :=
  t.p.onto (t.q.send z) (t.q.work.proj z) (by
    change e.symm (Q.proj (t.q.send z)) = _
    rw [← t.q.comm]
    exact e.symm_apply_apply _)

theorem rev (z : t.p.work.Y) :
    ∃ w, t.q.work.proj w = t.p.send z ∧ t.q.send w = t.p.work.proj z :=
  t.q.onto (t.p.send z) (t.p.work.proj z) (by
    change e (P.proj (t.p.send z)) = _
    rw [← t.p.comm]
    exact e.apply_symm_apply _)

def pair : t.q.work.Y ≃ t.p.work.Y where
  toFun z := (t.onto z).choose
  invFun z := (t.rev z).choose
  left_inv z := t.q.inj _ _
    ((t.rev _).choose_spec.1.trans (t.onto z).choose_spec.2)
    ((t.rev _).choose_spec.2.trans (t.onto z).choose_spec.1)
  right_inv z := t.p.inj _ _
    ((t.onto _).choose_spec.1.trans (t.rev z).choose_spec.2)
    ((t.onto _).choose_spec.2.trans (t.rev z).choose_spec.1)

@[simp] theorem proj_pair (z : t.q.work.Y) : t.p.work.proj (t.pair z) = t.q.send z :=
  (t.onto z).choose_spec.1

@[simp] theorem send_pair (z : t.q.work.Y) : t.p.send (t.pair z) = t.q.work.proj z :=
  (t.onto z).choose_spec.2

theorem iso : t.q.work.env.IsIso t.p.work.env t.pair := by
  intro I x y
  rw [t.p.rel,t.q.rel,t.proj_pair,t.proj_pair,t.send_pair,t.send_pair,and_comm]

theorem joined {W : World L.series} {z : W.Val (fun _ => t.q.work.Y)}
    (hz : W.Assigns (fun _ => t.q.work.env) z) :
    W.Sees (((Q.join t.p.work).aux.read L).comap (B:=fun _ => t.q.work.env)
      (fun _ => t.pair)) z ↔ W.Sees ((P.join t.q.work).aux.read L) z := by
  have hk := hz.map (.of_forall fun _ => t.iso.local)
  erw [World.sees_comap (.of_forall fun _ => t.iso.local),and_iff_right hz]
  change W.Sees ((Q.aux.pull t.p.work.loc + t.p.work.aux).read L) _ ↔
    W.Sees ((P.aux.pull t.q.work.loc + t.q.work.aux).read L) _
  erw [Test.read_add,Test.read_pull,World.sees_sup,World.sees_comap
    (.of_forall fun _ => t.p.work.loc),and_iff_right hk,t.p.see W _ hk,
    Test.read_add,Test.read_pull,World.sees_sup,World.sees_comap
    (.of_forall fun _ => t.q.work.loc),and_iff_right hz,t.q.see W _ hz]
  simp only [t.proj_pair,t.send_pair,and_comm]
end Twin

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] {A : Env Z} {V : Read L.series (fun _ => A)}
  {s b : ℝ}




namespace Deck
variable {a : Rows X} {d : Rows Y} (D : Deck A a d)

def drive (U : Read L.series (fun _ => A)) (s : ℝ) (slope : a.ι → ℝ) : Ramp L.series A where
  fixed := U
  n := Fintype.card a.ι
  terms i :=
    let j := (Fintype.equivFin a.ι).symm i
    ⟨a.α j,fun z => a.equiv (D.e z).1 j,s,slope j⟩

variable {U : Read L.series (fun _ => A)} {slope : a.ι → ℝ}
  {W : World L.series} {z : W.Val (fun _ => Z)}

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem sees_drive {u : ℝ} :
    W.Sees ((D.drive U s slope).read u) z ↔ W.Sees U z ∧ ∀ i,
       W.At (up (s + u*slope i)) (fun j w => a.equiv (D.e (z j w)).1 i) := by
  let g : a.ι → Gauge A := fun j => ⟨a.α j,fun z => a.equiv (D.e z).1 j,s,slope j⟩
  change W.Sees (U ⊔ univ.sup (fun i =>
    (g ((Fintype.equivFin a.ι).symm i)).read L.series u)) z ↔ _
  rw [World.sees_sup,World.sees_finset_sup,
    Equiv.forall_congr_left (Fintype.equivFin a.ι).symm]
  simp only [Equiv.symm_symm,Equiv.symm_apply_apply]
  exact ⟨fun h => ⟨h.1,fun i => (World.sees_tap.mp (h.2.2 i (mem_univ _))).2⟩,
    fun h => ⟨h.1,h.1.assigns,fun i _ => World.sees_tap.mpr ⟨h.1.assigns,h.2 i⟩⟩⟩

theorem zero :
    W.Sees ((D.drive U s slope).read 0) z ↔
      W.At (up s) (fun j w => (D.e (z j w)).1) ∧ W.Sees U z := by
  rw [D.sees_drive]
  simp only [zero_mul,add_zero]
  constructor
  · rintro ⟨h,hi⟩
    have hh : W.At (up s) (fun j w => a.equiv (D.e (z j w)).1) :=
      World.at_pi.mpr hi
    exact ⟨hh.of_factors (.of_forall fun _ _ _ h => a.equiv.injective h),h⟩
  exact fun h => ⟨h.2,fun i => h.1.map (fun _ x => a.equiv x i)⟩
end Deck

namespace Column
variable {I : Type} [Fintype I] (p : Ramp L.series A) (c : I → Column Z)
  {W : World L.series} {z : W.Val (fun _ => Z)}

theorem start_zero (hs : ∀ i, (c i).g.base = s)
    (hz : W.Sees ((target p c).read 0) z) :
    W.Sees (p.read 0) z ∧ ∀ i, (W.shift (-up s)).At (up (c i).h)
      (fun j w => (c i).clean (z j w)) := by
  obtain ⟨h,hx⟩ := (bundle_seen ..).mp hz
  refine ⟨h,fun i => ?_⟩
  rw [World.shift_at,sub_neg_eq_add,← up_add,add_comm,World.at_pi]
  intro j
  have hh := hx ⟨i,j⟩
  simpa only [pure,atom,Gauge.read,World.sees_tap,hs,zero_mul,add_zero] using
    (World.sees_tap.mp hh).2

theorem finish_zero (hs : ∀ i, (c i).g.base = s) (hz : W.Sees (p.read 0) z)
    (h : ∀ i, (W.shift (-up s)).At (up (c i).h) (fun j w => (c i).raw (z j w))) :
    W.Sees ((source p c).read 0) z := by
  refine (bundle_seen ..).mpr ⟨hz,?_⟩
  rintro ⟨i,j⟩
  have hh := h i
  rw [World.shift_at,sub_neg_eq_add,← up_add,add_comm] at hh
  simp only [actual,atom,Gauge.read,World.sees_tap,hs,zero_mul,add_zero]
  exact ⟨hz.assigns,hh.map (fun _ => ((c i).s.slice j.isLt).proj)⟩
end Column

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
  {s b c : ℝ}




namespace Raised
variable (r : Raised P L s b) {a : Rows X} (ha : a.env = A)
    (slope : a.ι → ℝ) {W : World L.series}
    {z : W.Val (fun _ => P.Y)}

def deck (r : Raised P L s b) {a : Rows X} (ha : a.env = A) : Deck P.env a r.rows where
  e := r.p.equiv
  iso := by rw [ha,r.env]; exact r.p.iso

def shared (r : Raised P L s b) {a : Rows X} (ha : a.env = A)
    (slope : a.ι → ℝ) : Ramp L.series P.env := (r.deck ha).drive r.U s slope

theorem seen {u : ℝ} :
    W.Sees ((r.shared ha slope).read u) z ↔ W.Sees r.U z ∧ ∀ i,
       W.At (up (s + u*slope i)) (fun j w => a.equiv (P.proj (z j w)) i) := by
  rw [shared,Deck.sees_drive]
  simp only [deck,r.p.proj]

theorem zero (hs : 0 ≤ s) :
    W.Sees ((r.shared ha slope).read 0) z ↔ W.Sees ((P.aux.read L).raise s) z := by
  rw [shared,Deck.zero]
  simp only [deck,r.p.proj]
  constructor
  · exact fun h => (World.sees_raise hs).mpr ((r.see W z h.2.assigns).mpr h)
  exact fun h => (r.see W z h.assigns).mp ((World.sees_raise hs).mp h)

variable {V : Read L.series (fun _ => P.env)} {t : a.ι → ℝ}

def Covers (r : Raised P L s b) {a : Rows X} (t : a.ι → ℝ)
    (V : Read L.series (fun _ => P.env)) : Prop :=
  ∀ (W : World L.series) (z : W.Val (fun _ => P.Y)), W.Sees r.U z →
    (∀ i, W.At (up (t i)) (fun j w => a.equiv (P.proj (z j w)) i)) → W.Sees V z

theorem covered (hc : r.Covers (a:=a) t V) : V ≤ r.U ⊔ (r.deck ha).pay L t := by
  refine Read.le_iff.mpr fun W z h => ?_
  rw [World.sees_sup,Deck.sees_pay] at h
  simp only [deck,r.p.proj] at h
  exact hc W z h.1 h.2.2

def budget (r : Raised P L s b) {a : Rows X} (ha : a.env = A)
    {t : a.ι → ℝ} (ht : ∀ i, 0 ≤ t i) (hc : r.Covers (a:=a) t V) : ScheduleCost V s :=
  (r.deck ha).schedule s ht r.pay (r.covered ha hc)

theorem total (ht : ∀ i, 0 ≤ t i) (hc : r.Covers (a:=a) t V) :
    (r.budget ha ht hc).total = charge a (fun i => t i - s) + (P.base+b) :=
  (r.deck ha).scheduled ht r.pay (r.covered ha hc)
end Raised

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




theorem sees_steps (P : Shadow.Stage K A) (R : Shadow.Stage K P.env)
    {W : World L.series} {z : W.Val (fun _ => R.Y)} :
    W.Sees ((P.join R).aux.read L) z ↔
    W.Sees (P.aux.read L) (fun i w => R.proj (z i w)) ∧ W.Sees (R.aux.read L) z := by
  change W.Sees ((P.aux.pull R.loc + R.aux).read L) z ↔ _
  rw [Test.read_add,Test.read_pull,World.sees_sup,World.sees_comap (.of_forall fun _ => R.loc)]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.assigns,h.1⟩,h.2⟩⟩

namespace Twin
variable (t : Twin P Q L e) {I : Type} [Fintype I] (c : I → Column t.q.work.Y)
  (r : Raised (P.join t.q.work) L s b) {a : Rows X} (ha : a.env = A)
  (slope : a.ι → ℝ) {V : Read L.series (fun _ => P.env)}
  {U : Read L.series (fun _ => Q.env)}

def Literal (t : Twin P Q L e) {I : Type} (c : I → Column t.q.work.Y)
    (V : Read L.series (fun _ => P.env)) :=
  ∀ (W : World L.series) (z : W.Val (fun _ => t.q.work.Y)),
    W.Sees V (fun i w => t.q.work.proj (z i w)) →
    W.Sees (P.aux.read L) (fun i w => t.q.work.proj (z i w)) ∧
      ∀ i, W.At (up (c i).h) (fun j w => (c i).raw (z j w))

def Pure (t : Twin P Q L e) {I : Type} (c : I → Column t.q.work.Y)
    (U : Read L.series (fun _ => Q.env)) :=
  ∀ (W : World L.series) (z : W.Val (fun _ => t.q.work.Y)),
    W.Sees (Q.aux.read L) (fun i w => t.q.send (z i w)) →
    (∀ i, W.At (up (c i).h) (fun j w => (c i).clean (z j w))) →
    W.Sees U (fun i w => t.q.send (z i w))

theorem finish (hs : 0 ≤ s) (hx : ∀ i, (c i).g.base = s) (hv : t.Literal c V) :
    (Column.source (r.shared ha slope) c).read 0 ≤ (extendRead t.q.work V).raise s := by
  refine Read.le_iff.mpr fun W z hz => ?_
  have hm := (World.sees_raise hs).mp hz
  erw [extendRead,World.sees_sup,World.sees_comap (.of_forall fun _ => t.q.work.loc)] at hm
  obtain ⟨hp,hraw⟩ := hv (W.shift (-up s)) z hm.1.2
  refine Column.finish_zero _ _ hx ?_ hraw
  exact (r.zero ha slope hs).mpr ((World.sees_raise hs).mpr
    ((sees_steps P t.q.work).mpr ⟨hp,hm.2⟩))

theorem start (hs : 0 ≤ s) (hx : ∀ i, (c i).g.base = s) (hu : t.Pure c U) :
    ((extendRead t.p.work U).comap (B:=fun _ => t.q.work.env)
      (fun _ => t.pair)).raise s ≤ (Column.target (r.shared ha slope) c).read 0 := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hr,hclean⟩ := Column.start_zero _ _ hx hz
  have hm := (World.sees_raise hs).mp ((r.zero ha slope hs).mp hr)
  have h := (t.joined hm.assigns).mpr hm
  erw [World.sees_comap (.of_forall fun _ => t.iso.local)] at h
  obtain ⟨hq,hp⟩ := (sees_steps Q t.p.work).mp h.2
  rw [World.sees_raise hs,World.sees_comap (.of_forall fun _ => t.iso.local),extendRead,
    World.sees_sup,World.sees_comap (.of_forall fun _ => t.p.work.loc)]
  refine ⟨h.1,⟨hp.assigns,?_⟩,hp⟩
  simp only [t.proj_pair] at hq ⊢
  exact hu (W.shift (-up s)) z hq hclean
end Twin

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



namespace Twin
variable (t : Twin P Q L e) {I : Type} [Fintype I] (c : I → Column t.q.work.Y)
  (r : Raised (P.join t.q.work) L s b) {a : Rows X} (ha : a.env = A)
  (slope : a.ι → ℝ) {V : Read L.series (fun _ => P.env)}
  (F : Forest L Q.env) {u : ℝ}

structure Endpoints (t : Twin P Q L e) {I : Type} [Fintype I]
    (c : I → Column t.q.work.Y) (r : Raised (P.join t.q.work) L s b)
    {a : Rows X} (ha : a.env = A) (slope : a.ι → ℝ)
    (V : Read L.series (fun _ => P.env)) (F : Forest L Q.env) (u : ℝ) where
  positive : 0 ≤ s
  base : ∀ i, (c i).g.base = s
  common : ∀ i, (c i).g.span = u
  paired : ∀ i, (c i).Paired (r.shared ha slope)
  literal : t.Literal c V
  clean : t.Pure c F.observations
  high : a.ι → ℝ
  back : a.ι → ℝ
  nnHigh : ∀ i, 0 ≤ high i
  nnBack : ∀ i, 0 ≤ back i
  first : r.Covers (a:=a) high ((Column.source (r.shared ha slope) c).read (2*u))
  last : r.Covers (a:=a) back ((Column.target (r.shared ha slope) c).read (-u))

namespace Endpoints
variable {t c r ha slope F}
  (m : t.Endpoints c r ha slope V F u)

def receipt (m : t.Endpoints c r ha slope V F u) : Receipt V where
  stage := t.q.work
  Y := Q.Y
  N := Q.env
  field := F
  extra := t.p.work
  pair := t.pair
  iso := t.iso
  shared := r.shared ha slope
  I := I
  requests := c
  shift := s
  pos := m.positive
  span := u
  common := m.common
  paired := m.paired
  start := t.start c r ha slope m.positive m.base m.clean
  finish := t.finish c r ha slope m.positive m.base m.literal
  upper := r.budget ha m.nnHigh m.first
  reverse := r.budget ha m.nnBack m.last

theorem bound :
    m.receipt.bound = P.base + 4 * (F.low - Q.base) -
      2 * charge a (fun i => m.back i - s) -
      charge a (fun i => m.high i - s) - 3*b - Q.err := by
  change 4 * (F.low + t.p.work.base) - 2 * (r.budget ha m.nnBack m.last).total -
    (r.budget ha m.nnHigh m.first).total - (t.q.work.base + t.q.work.err) = _
  rw [r.total,r.total,t.p.base,t.q.err]
  change 4 * (F.low + P.base) - 2 * (_ + (P.base + t.q.work.base + b)) -
    (_ + (P.base + t.q.work.base + b)) - (t.q.work.base + Q.err) = _
  rw [t.q.base]
  ring
end Endpoints
end Twin

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
