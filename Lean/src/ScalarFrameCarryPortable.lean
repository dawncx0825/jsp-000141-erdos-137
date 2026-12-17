import ScalarFrameCarryCertified
import ScalarFramePriorRobustRun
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




def Raised.allow (r : Raised P L s b) (h : b ≤ c) : Raised P L s c where
  p := r.p
  rows := r.rows
  env := r.env
  U := r.U
  pay := r.pay.weaken (Asymptotic.const_le.mpr (by gcongr))
  see := r.see

structure Solid (P : Shadow.Stage K A) (L : ScaledModel v κ) (s b : ℝ) where
  r : Raised P L s b
  retain : P.aux.read L ≤ r.U

namespace Solid

def allow (x : Solid P L s b) (h : b ≤ c) : Solid P L s c :=
  ⟨x.r.allow h,x.retain⟩

def start (K : Type) [Field K] [NumberField K] (A : Env X)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (s : ℝ) :
    Solid (Shadow.Stage.start K A) L s 0 :=
  ⟨Raised.start K A L s,show ((0 : Test K A).read L) ≤ ⊥ by simp⟩

def join (x : Solid P L s b) (y : Solid Q L s c) : Solid (P.join Q) L s (b+c) where
  r := x.r.join y.r
  retain := by
    refine Read.le_iff.mpr fun W z hz => ?_
    change W.Sees (x.r.U.comap (B:=fun _ => Q.env) (fun _ => Q.proj) ⊔ y.r.U) z at hz
    erw [World.sees_sup,World.sees_comap (.of_forall fun _ => Q.loc)] at hz
    exact (sees_steps P Q).mpr ⟨hz.1.2.mono x.retain,hz.2.mono y.retain⟩

variable {J S : Type} [Fintype J] [Finite S] {C : Cut} {f : X → J → 𝓞 K}
  (a : Module.Basis S ℤ (𝓞 K)) (hf : A.Typed C.I f) (r : J → ℝ) (ℓ : ℝ)
  {H R : ℝ} (L : ScaledModel v κ)

def box (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(a.equivFun (f x j) i : ℝ)| ≤ Real.exp (r j)) (hs : 0 ≤ s) :
    Solid (Shadow.Stage.box a hf r ℓ hH hR hℓ hr hub hx) L s
      (overhead C (Nat.card (J × S)) (H+s) R ℓ) where
  r := Raised.box a hf r ℓ L hH hR hℓ hr hub hx hs
  retain := by
    change (tests a hf r ℓ H).read L ≤ (tests a hf r ℓ (H+s)).read L
    refine Read.le_iff.mpr fun W z hz => ?_
    rw [Shadow.see] at hz ⊢
    exact ⟨hz.1,fun j => (hz.2 j).mono (by linarith)⟩
end Solid

structure Portable (P : Shadow.Stage K A) (s : ℝ) : Prop where
  raised : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ), Nonempty (Solid P L s (2*P.err))
  copy : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {Z : Type} [Finite Z] [Nonempty Z]
    {B : Env Z} {f : Z → X}, B.Local A f →
    ∃ t : Copy P L B f, Nonempty (Solid t.work L s (2*t.work.err))

namespace Portable
theorem start (K : Type) [Field K] [NumberField K] (A : Env X) (s : ℝ) :
    Portable (Shadow.Stage.start K A) s where
  raised L := ⟨(Solid.start K A L s).allow (show 0 ≤ 2*(0:ℝ) by simp)⟩
  copy := by
    intro v κ L Z _ _ B f hf
    exact ⟨Copy.start K L hf,⟨(Solid.start K B L s).allow (show 0 ≤ 2*(0:ℝ) by simp)⟩⟩

theorem join (h : Portable P s) (k : Portable Q s) : Portable (P.join Q) s where
  raised L := by
    obtain ⟨p⟩ := h.raised L
    obtain ⟨q⟩ := k.raised L
    exact ⟨(p.join q).allow (show _ ≤ 2*(Q.err+P.err) by linarith)⟩
  copy := by
    intro v κ L Z _ _ B f hf
    obtain ⟨p,⟨x⟩⟩ := h.copy L hf
    obtain ⟨q,⟨y⟩⟩ := k.copy L p.loc
    exact ⟨p.join q,⟨(x.join y).allow
      (show _ ≤ 2*(q.work.err+p.work.err) by linarith)⟩⟩

open SectorTap
variable {J S : Type} [Fintype J] [Finite S] {C : Cut} {g : X → J → 𝓞 K}
  (a : Module.Basis S ℤ (𝓞 K)) (hg : A.Typed C.I g) (r : J → ℝ) (ℓ : ℝ)
  {H R : ℝ}

theorem twice {n : ℝ} (hn : 0 ≤ n) (hR : 0 ≤ R) (hu : s ≤ H) :
    overhead C n (H+s) R ℓ ≤ 2 * overhead C n H R ℓ := by
  rw [← overhead_scale]
  unfold overhead fee
  have hC := C.J.mass_pos.le
  have hD := sub_nonneg.mpr C.I.lt.le
  have ht : H+s ≤ 2*H := by linarith
  gcongr

theorem box (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(a.equivFun (g x j) i : ℝ)| ≤ Real.exp (r j)) (hs : 0 ≤ s) (hu : s ≤ H) :
    Portable (Shadow.Stage.box a hg r ℓ hH hR hℓ hr hub hx) s where
  raised L := ⟨(Solid.box a hg r ℓ L hH hR hℓ hr hub hx hs).allow
    (twice (C:=C) ℓ (Nat.cast_nonneg (Nat.card (J × S))) hR hu)⟩
  copy := by
    intro v κ L Z _ _ B f hf
    exact ⟨Copy.box a hg r ℓ L hH hR hℓ hr hub hx hf,⟨(Solid.box a (hg.comp hf)
      r ℓ L hH hR hℓ hr hub (fun z => hx (f z)) hs).allow
        (twice (C:=C) ℓ (Nat.cast_nonneg (Nat.card (J × S))) hR hu)⟩⟩

section
open Jets
variable {D : Type} {n d : ℕ} {e h : ℝ} {w : D → ℝ} {I : D → Fin n → Sector}
  {T : Finset D} {G : Sector} {x : D → X → Vec K n}

theorem run (hh : 0 ≤ h) (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s) (hu : s ≤ h)
    (M : Circuit K D n e w I d T G)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i)) :
    Portable (M.run a hh hℓ ht).work s := by
  induction M generalizing X with
  | leaf => exact start K A s
  | @gate d T U j he hd M N B ih ik =>
    let Y := M.run a hh hℓ ht
    let Z := N.run a hh hℓ (through_typed ht Y.work)
    let f := Runtime.product j Y Z B
    have h0 : s ≤ levelTop h d := hu.trans
      (by simpa [levelTop] using (level_mono hh (Nat.zero_le d)))
    exact ((ih ht).join (ik (through_typed ht Y.work))).join
      (box a (Runtime.product_typed j Y Z B) (fun _ => radius a f) ℓ
        (Runtime.level_nonneg hh d) (radius_nonneg a f) hℓ (fun _ => radius_nonneg a f)
        (fun _ => le_rfl) (Shadow.fits a f) hs h0)
end
end Portable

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
structure Mounted (t : Twin P Q L e) (s : ℝ) where
  solid : Solid (P.join t.q.work) L s (2 * P.err + 2 * Q.err)

theorem mount (L : ScaledModel v κ) (h : A.IsIso B e)
    (hp : Portable P s) (hq : Portable Q s) : ∃ t : Twin P Q L e, Nonempty (Mounted t s) := by
  obtain ⟨p,_⟩ := hp.copy L (h.symm.local.comp Q.loc)
  obtain ⟨q,⟨r⟩⟩ := hq.copy L (h.local.comp P.loc)
  obtain ⟨x⟩ := hp.raised L
  exact ⟨⟨p,q⟩,⟨⟨(x.join r).allow (by rw [q.err])⟩⟩⟩

variable {t : Twin P Q L e} (m : Mounted t s) {W : World L.series}
  {z : W.Val (fun _ => t.q.work.Y)}
theorem retained (hz : W.Sees m.solid.r.U z) :
    W.Sees (P.aux.read L) (fun i w => t.q.work.proj (z i w)) ∧
    W.Sees (Q.aux.read L) (fun i w => t.q.send (z i w)) := by
  obtain ⟨h,k⟩ := (sees_steps P t.q.work).mp (hz.mono m.solid.retain)
  exact ⟨h,(t.q.see W z k.assigns).mp k⟩

end Twin

namespace Receipt
variable {V : Read L.series (fun _ => A)}
theorem extend_twice (V : Read L.series (fun _ => A)) (P : Shadow.Stage K A)
    (R : Shadow.Stage K P.env) :
    extendRead (P.join R) V = extendRead R (extendRead P V) := by
  refine Read.ext fun W z _ => ?_
  erw [extendRead,World.sees_sup,World.sees_comap (.of_forall fun _ => (P.join R).loc),
    sees_steps P R,extendRead,World.sees_sup,World.sees_comap (.of_forall fun _ => R.loc),
    extendRead,World.sees_sup,World.sees_comap (.of_forall fun _ => P.loc)]
  exact ⟨fun h => ⟨⟨h.1.1,⟨h.2.1.assigns,h.1.2⟩,h.2.1⟩,h.2.2⟩,
    fun h => ⟨⟨h.1.1,h.1.2.1.2⟩,h.1.2.2,h.2⟩⟩

def prepend (P : Shadow.Stage K A) (r : Receipt (extendRead P V)) : Receipt V where
  stage := P.join r.stage
  Y := r.Y
  N := r.N
  field := r.field
  extra := r.extra
  pair := r.pair
  iso := r.iso
  shared := r.shared
  I := r.I
  requests := r.requests
  shift := r.shift
  pos := r.pos
  span := r.span
  common := r.common
  paired := r.paired
  start := r.start
  finish := by erw [extend_twice]; exact r.finish
  upper := r.upper
  reverse := r.reverse

theorem bound_prepend (P : Shadow.Stage K A) (r : Receipt (extendRead P V)) :
    (prepend P r).bound = r.bound - (P.base + P.err) := by
  change 4*r.low - 2*r.reverse.total - r.upper.total -
    (P.base+r.stage.base+(r.stage.err+P.err)) = _
  rw [bound]
  ring
end Receipt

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




theorem charge_ends (a : Rows X) (high back : a.ι → ℝ) (s h : ℝ)
    (ht : ∀ i, high i + 2*back i ≤ 3*(s+h)) :
    2*charge a (fun i => back i - s) + charge a (fun i => high i - s) ≤
    3*charge a (fun _ => h) := by
  unfold charge
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn : 0 ≤ log (Nat.card (a.α i)) :=
    Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=a.α i)))
  have hh := mul_le_mul_of_nonneg_left (ht i) (mul_nonneg (a.tag i).mass_pos.le hn)
  linarith only [hh]

namespace Twin.Endpoints
variable {t : Twin P Q L e} {I : Type} [Fintype I] {c : I → Column t.q.work.Y}
  {a : Rows X} {ha : a.env = A} {slope : a.ι → ℝ} {V : Read L.series (fun _ => P.env)}
  {F : Forest L Q.env} {u : ℝ} {m : Mounted t s}

theorem bill (f : t.Endpoints c m.solid.r ha slope V F u)
    {h M x y : ℝ} (hf : M - x ≤ F.low - Q.base)
    (hm : charge a (fun _ => h) ≤ M + y)
    (hv : ∀ i, f.high i + 2*f.back i ≤ 3*(s+h)) :
    P.base + M - (4*x + 3*y + 6*P.err + 7*Q.err) ≤ f.receipt.bound := by
  rw [f.bound]
  linarith only [charge_ends a f.high f.back s h hv,hf,hm]

end Twin.Endpoints

open Profile
variable [Profiles] [Bose] [Degree.SegreTheory]

def GoodOpening (B₀ : WindowPrice.System K) (P : Shadow.Stage K A)
    (T : Test K P.env) (s M ε : ℝ) :=
  ∀ L : ScaledModel B₀.v₀ 0, ∃ (R : Shadow.Stage K P.env)
    (Z : Type) (_ : Finite Z) (_ : Nonempty Z) (B : Env Z) (Q : Shadow.Stage K B)
    (e : X ≃ Z) (t : Twin (P.join R) Q L e) (m : Twin.Mounted t s)
    (I : Type) (_ : Fintype I) (c : I → Column t.q.work.Y)
    (a : Rows X) (ha : a.env = A) (slope : a.ι → ℝ) (F : Forest L Q.env)
    (u h x y : ℝ) (f : t.Endpoints c m.solid.r ha slope (extendRead R (T.read L)) F u),
    M - x ≤ F.low - Q.base ∧ charge a (fun _ => h) ≤ M+y ∧
    (∀ i, f.high i + 2*f.back i ≤ 3*(s+h)) ∧
    4*x + 3*y + 6*P.err + 7*R.err + 7*Q.err ≤ ε

theorem GoodOpening.opening {B₀ : WindowPrice.System K} {T : Test K P.env} {M ε : ℝ}
    (g : GoodOpening B₀ P T s M ε) : Opening B₀ T (P.base + M - ε) := by
  intro L
  obtain ⟨R,Z,_,_,B,Q,e,t,m,I,_,c,a,ha,slope,F,u,h,x,y,f,hf,hm,hv,hb⟩ := g L
  refine ⟨Receipt.prepend R f.receipt,?_⟩
  erw [Receipt.bound_prepend]
  have h₀ := f.bill hf hm hv
  change P.base+R.base + M - (4*x + 3*y + 6*(R.err + P.err) + 7*Q.err) ≤ _ at h₀
  exact le_sub_iff_add_le.mpr (le_trans
    (show P.base + M - ε + (R.base + R.err) ≤
      P.base+R.base+M - (4*x + 3*y + 6*(R.err+P.err) + 7*Q.err) by linarith only [hb]) h₀)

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



namespace Raised
variable {P₀ : Shadow.Stage K A} (r : Raised P₀ L s b) {a : Rows X} (ha : a.env = A)
  (slope : a.ι → ℝ) {I : Type} [Fintype I] (c : I → Column P₀.Y)
  {u : ℝ} {t : a.ι → ℝ}

def Pins (r : Raised P₀ L s b) {a : Rows X} (t : a.ι → ℝ)
    (W : World L.series) (z : W.Val (fun _ => P₀.Y)) :=
  W.Sees r.U z ∧ ∀ i, W.At (up (t i)) (fun j w => a.equiv (P₀.proj (z j w)) i)

theorem pins_drive {W : World L.series} {z : W.Val (fun _ => P₀.Y)}
    (ht : ∀ i, s+u*slope i ≤ t i) (h : r.Pins (a:=a) t W z) :
    W.Sees ((r.shared ha slope).read u) z :=
  (r.seen ha slope).mpr ⟨h.1,fun i => (h.2 i).cool (by simpa using ht i)⟩

theorem raw_cover (ht : ∀ i, s+u*slope i ≤ t i)
    (hr : ∀ (W : World L.series) (z : W.Val (fun _ => P₀.Y)), r.Pins (a:=a) t W z →
      ∀ i, ∀ j : Fin (c i).n, W.At (up ((c i).g.base + (c i).h + u*(c i).degree j))
        (fun l w => ((c i).s.slice j.isLt).proj ((c i).raw (z l w)))) :
    r.Covers (a:=a) t ((Column.source (r.shared ha slope) c).read u) := by
  intro W z hz h
  refine (bundle_seen ..).mpr ⟨r.pins_drive ha slope ht ⟨hz,h⟩,?_⟩
  rintro ⟨i,j⟩
  exact World.sees_tap.mpr ⟨hz.assigns,hr W z ⟨hz,h⟩ i j⟩

theorem field_cover (ht : ∀ i, s+u*slope i ≤ t i)
    (hr : ∀ (W : World L.series) (z : W.Val (fun _ => P₀.Y)), r.Pins (a:=a) t W z →
      ∀ i, ∀ j : Fin (c i).n, W.At (up ((c i).g.base + (c i).h + u*(c i).degree j))
        (fun l w => (c i).clean (z l w) j)) :
    r.Covers (a:=a) t ((Column.target (r.shared ha slope) c).read u) := by
  intro W z hz h
  refine (bundle_seen ..).mpr ⟨r.pins_drive ha slope ht ⟨hz,h⟩,?_⟩
  rintro ⟨i,j⟩
  exact World.sees_tap.mpr ⟨hz.assigns,hr W z ⟨hz,h⟩ i j⟩
end Raised

structure Tilt (a : Rows X) where
  slope : a.ι → ℝ
  bounded : ∀ i, -1 ≤ slope i ∧ slope i ≤ 0

namespace Tilt
variable {a : Rows X} (T : Tilt a) {h u : ℝ}

def high (T : Tilt a) (s h u : ℝ) (i : a.ι) := s+h+2*u*T.slope i
def back (T : Tilt a) (s h u : ℝ) (i : a.ι) := s+h-u*T.slope i
omit [Finite X] [Nonempty X] in
theorem balance (s h u : ℝ) (i : a.ι) :
    T.high s h u i + 2 * T.back s h u i = 3*(s+h) := by unfold high back; ring
omit [Finite X] [Nonempty X] in
theorem nn (hh : 0 ≤ h) (hu : 0 ≤ u) (hs : 2*u ≤ s) (i : a.ι) :
    0 ≤ T.high s h u i ∧ 0 ≤ T.back s h u i := by
  unfold high back
  obtain ⟨hi,hj⟩ := T.bounded i
  constructor <;> nlinarith
end Tilt

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
