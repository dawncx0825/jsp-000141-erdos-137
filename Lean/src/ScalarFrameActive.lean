import ScalarStage

/- Arbitrary slot-dependent ties are harmless. The pulled-back
coordinate subspaces are exactly the direct packet levels. -/
namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset Sink Setting Filter Topology
open scoped Classical
noncomputable section

variable {I E : Type} [Field E] [Fintype I] [DecidableEq I]

theorem change_mem {R : Matrix I I E} (hd : R.det ≠ 0)
    (q : I → ℕ) (L : ℕ → Submodule E (I → E)) (h : Adapted L q R)
    (x : I → E) (m : ℕ) :
    change R hd x ∈ L m ↔ ∀ i, q i < m → x i = 0 := by
  rw [← (h m).1]
  constructor
  · intro hx i hi
    suffices ((change R hd).symm (change R hd x)) i = 0 by simpa using this
    refine Submodule.span_induction (p:=fun y _ => ((change R hd).symm y) i = 0)
      ?_ (by simp) ?_ ?_ hx
    · rintro _ ⟨j,rfl⟩
      have he : change R hd (Pi.single j.val 1) = R j.val := single_one_vecMul _ _
      have hj : i ≠ j.val := fun e => (not_le.mpr hi) (e.symm ▸ j.property)
      change (change R hd).symm (R j.val) i = 0
      rw [← he,LinearEquiv.symm_apply_apply,Pi.single_eq_of_ne hj]
    · intro y z _ _ hy hz
      simp [hy,hz]
    · intro a y _ hy
      simp [hy]
  · intro hx
    change x ᵥ* R ∈ _
    rw [vecMul_eq_sum]
    apply Submodule.sum_mem
    intro i _
    rcases lt_or_ge (q i) m with hi|hi
    · rw [hx i hi,zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

variable [NumberField E] {S C X : Type} {N m d : ℕ}
    {T D : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {ts : List (Row E S N)} (R : Rack ts T B hb)

theorem rack_mem (l : ℕ) (s : S) (h : ℕ) (e : ts.length*(2*N+1)=m) (x : Fin m → E) :
    (∀ j, rackMap R l (reshape e x) j ∈ ts.get j (s,h)) ↔
      ∀ i : Fin m, (T i).orderAt s < h → x i = 0 := by
  have he (j : Fin ts.length) := change_mem ((R j).det l) _ _
    ((R j).flag l s) (reshape e x j) h
  let σ : Fin ts.length × Fin (2*N+1) ≃ Fin m :=
    finProdFinEquiv.trans (finCongr e)
  have hs (j : Fin ts.length) (i : Fin (2*N+1)) :
      (σ (j,i)).val = j.val*(2*N+1)+i.val := by
    change i.val+(2*N+1)*j.val = _
    rw [mul_comm (2*N+1) j.val,add_comm i.val]
  constructor
  · intro hz i
    obtain ⟨⟨j,k⟩,rfl⟩ := σ.surjective i
    rw [hs]
    exact (he j).mp (hz j) k
  · intro hz j
    refine (he j).mpr fun i => ?_
    have hh := hz (σ (j,i))
    rw [hs] at hh
    exact hh

namespace Stage
variable {A : Chain E (Space E N) (S × ℕ)} (P : Stage A T D B hb m d)

theorem initial_mem (l : ℕ) (s : S) (h : ℕ) (x : Fin m → E) :
    P.initial l x ∈ A.input (s,h) ↔
      ∀ i : Fin m, (T i).orderAt s < h → x i = 0 := by
  rw [P.built.inputs.table_direct P.built.direct.2,
    show P.built.inputs.table (P.initial l x) = rackMap P.first l (reshape P.ht x)
      from P.built.inputs.table.apply_symm_apply _]
  exact rack_mem P.first l s h P.ht x

theorem initial_lift (l : ℕ) (s : S) (h : ℕ) (x : A.input (s,h)) :
    ∀ i : Fin m, (T i).orderAt s < h → (P.initial l).symm x.val i = 0 := by
  rw [← P.initial_mem,LinearEquiv.apply_symm_apply]
  exact x.property

end Stage
end
end Erdos137.Scalar.Frame
