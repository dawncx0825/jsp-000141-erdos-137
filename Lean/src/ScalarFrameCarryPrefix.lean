import ScalarFrameCarryModuli
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}
namespace Context
variable (c : Context K I) (hp : 0 < n) (D : I → ℕ)
variable {Q : Type} [Fintype Q] {J : Sector} {u : Fin n → ℕ} {m : ℕ} {t : ℝ}


def all (Q : Type) : (Q → Vec K n) →+ (Q → c.Global hp D) :=
  AddMonoidHom.pi fun i => (c.reduce hp D).comp (Pi.evalAddMonoidHom _ i)

theorem all_surj (Q : Type) : Function.Surjective (c.all hp D Q) :=
  fun z => ⟨fun i => (c.surj hp D (z i)).choose,
    funext fun i => (c.surj hp D (z i)).choose_spec⟩

def ask (K : Type) [Field K] (Q : Type) (n : ℕ) (J : Sector) (u : Fin n → ℕ)
    (t : ℝ) (i : Q × Fin n) : Query K (Q → Vec K n) J where
  g := ⟨⟨fun x => x i.1 i.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  cut := .full J
  narrow := le_rfl
  m := u i.2
  t := t

theorem coded (h : c.Moduli D u) (hu : ∀ j, u j ≠ 0) :
    Coded (c.all hp D Q) (ask K Q n J u t) t :=
  fun i => ⟨hu i.2,le_rfl,fun x y hxy =>
    (c.coordinates hp D h (x i.1) (y i.1)).mp (congrFun hxy i.1) i.2⟩

theorem first (h : c.Moduli D u) (hm : ∀ i, m ∣ u i) (Q : Type) :
    ∃ φ : (Q → c.Global hp D) →+ (Q × Fin n → ModO K m), Function.Surjective φ ∧
      ∀ z i, φ (c.all hp D Q z) i = modO m (flat z i) := by
  let g : (Q → Vec K n) →+ (Q × Fin n → ModO K m) :=
    AddMonoidHom.pi fun i => (modO m).toAddMonoidHom.comp (ask K Q n default u 0 i).g.toAddMonoidHom
  have valid : (c.all hp D Q).ker ≤ g.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx ⊢
    ext ⟨q,j⟩
    have he := (c.coordinates hp D h (x q) 0).mp
      ((congrFun hx q).trans ((c.reduce hp D).map_zero).symm) j
    rw [Pi.zero_apply,map_zero,modO_eq_zero] at he
    change modO m (x q j) = 0
    rw [modO_eq_zero]
    exact dvd_trans (by simpa using map_dvd (Nat.castRingHom (𝓞 K)) (hm j) :
      (m:𝓞 K) ∣ (u j : 𝓞 K)) he
  let φ := (c.all hp D Q).liftOfSurjective (c.all_surj hp D Q) ⟨g,valid⟩
  have he (z : Q → Vec K n) : φ (c.all hp D Q z) = g z :=
    AddMonoidHom.liftOfRightInverse_comp_apply ..
  refine ⟨φ,?_,fun z i => congrFun (he z) i⟩
  intro y
  let x : Q → Vec K n := fun q i => (modO_surjective (y (q,i))).choose
  refine ⟨c.all hp D Q x,(he x).trans ?_⟩
  exact funext fun i => (modO_surjective (y i)).choose_spec

end Context

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
