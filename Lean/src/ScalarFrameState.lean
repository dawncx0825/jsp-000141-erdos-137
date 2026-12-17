import ScalarFrameActive

namespace Erdos137.Scalar
open Module LinearMap NumberField Finset
open scoped Classical
noncomputable section
variable {E I U V : Type} [Field E] [AddCommGroup U] [Module E U]
  [AddCommGroup V] [Module E V]

def active (E : Type) [Field E] (q : I → ℕ) (m : ℕ) : Submodule E (I → E) where
  carrier := {x | ∀ i, q i < m → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i hi := by rw [Pi.add_apply,hx i hi,hy i hi,zero_add]
  smul_mem' c _ hx i hi := by rw [Pi.smul_apply,hx i hi,smul_zero]

def onLevel (L : Submodule E U) (M : Submodule E V) (f : U ≃ₗ[E] V)
    (h : ∀ x, f x ∈ M ↔ x ∈ L) : L ≃ₗ[E] M where
  toFun x := ⟨f x.val,(h _).mpr x.property⟩
  invFun y := ⟨f.symm y.val,(h _).mp (by rw [f.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (f.symm_apply_apply _)
  right_inv y := Subtype.ext (f.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add f _ _)
  map_smul' c x := Subtype.ext (map_smul f _ _)

def transport (f : U ≃ₗ[E] V) (P : Module.End E V) : Module.End E U :=
  f.symm.toLinearMap.comp (P.comp f.toLinearMap)

theorem transport_det (f : U ≃ₗ[E] V) (P : Module.End E V) :
    LinearMap.det (transport f P) = LinearMap.det P := LinearMap.det_conj P f.symm

theorem transport_apply (f : U ≃ₗ[E] V) (P : Module.End E V) (x : U) :
    f (transport f P x) = P (f x) := f.apply_symm_apply _

variable [FiniteDimensional E V]

theorem lift_invertible (P : Module.End E V) (h : LinearMap.det P ^ 2 = 1) :
    Function.Bijective P := by
  have hu : IsUnit (LinearMap.det P) := isUnit_iff_ne_zero.mpr (fun h0 => by simp [h0] at h)
  exact (Module.End.isUnit_iff P).mp ((LinearMap.isUnit_iff_isUnit_det P).mpr hu)

namespace Frame.Stage
open Sink Setting
variable [NumberField E] {S C X : Type} {N m d : ℕ}
    {T D : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {A : Chain E (Space E N) (S × ℕ)} (P : Stage A T D B hb m d)

def src (E : Type) [Field E] (m : ℕ) (T : ℕ → Request S C X) (s : S) (h : ℕ) := active E (fun i : Fin m => (T i).orderAt s) h

def front (l : ℕ) (s : S) (h : ℕ) : src (E:=E) (m:=m) (T:=T) s h ≃ₗ[E] A.input (s,h) :=
  onLevel _ _ (P.initial l) (P.initial_mem l s h)

theorem triangular_lift (l : ℕ) (s : S) (h : ℕ) :
    let W := src (E:=E) (m:=m) (T:=T) s h
    let ins := P.ts.map (fun T => T (s,h))
    let os := P.xs.map (fun T => T (s,h)) ++ A.output (s,h) :: P.ys.map (fun T => T (s,h))
    ∃ (cs : List (A.U →ₗ[E] Space E N)) (R : Module.End E W),
      cs.length = os.length ∧ (cs.zip os).Perm (P.us.zip ins) ∧
      LinearMap.det R ^ 2 = 1 ∧ ∀ x : W,
        Leads (Chain.vals (P.fs ++ A.read :: P.gs) (P.initial l (R x).val))
          (Chain.vals cs (P.initial l x.val)) := by
  intro W ins outs
  obtain ⟨_,_,cs,D,hc,hp,hd,hl⟩ := P.built.triangular (s,h)
  refine ⟨cs,transport (P.front l s h) D,hc,hp,by rw [transport_det,hd],?_⟩
  intro x
  have he := congrArg Subtype.val (transport_apply (P.front l s h) D x)
  change P.initial l ((transport (P.front l s h) D) x).val = _ at he
  rw [he]
  exact hl _

end Frame.Stage
end
end Erdos137.Scalar
