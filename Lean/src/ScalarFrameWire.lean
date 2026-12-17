import ScalarFrameState
import ScalarPorts

namespace Erdos137.Scalar.Sink
open Module LinearMap Chain
open scoped Classical
noncomputable section
variable {E S : Type} [Field E] {n d m : ℕ} {xs ys : List (S → ℕ)}

def rowOrder (xs : List (S → ℕ)) (hx : xs.length = n) (s : S) (i : Fin n) :=
  xs.get (Fin.cast hx.symm i) s

namespace Circuit
variable (C : Circuit E S xs ys d) (hi : xs.length = n) (ho : ys.length = m)

def openInput : (Fin n → E) ≃ₗ[E] C.U :=
  (LinearEquiv.funCongrLeft E E (finCongr (C.card.trans hi))).trans C.input.equiv.symm

theorem openInput_eq (x : Fin n → E) (i : Fin C.a.length) :
    C.a.get i (C.openInput hi x) = x (Fin.cast (C.card.trans hi) i) :=
  congrFun (C.input.equiv.apply_symm_apply _) i

theorem openInput_mem (s : S) (h : ℕ) (x : Fin n → E) :
    C.openInput hi x ∈ C.L (s,h) ↔ x ∈ active E (rowOrder xs hi s) h := by
  rw [C.direct,zip_iff _ _ C.card (fun f p => f (C.openInput hi x) ∈ scalar E p (s,h))]
  simp_rw [C.openInput_eq]
  constructor
  · intro hh i hl
    have hz := hh (Fin.cast (C.card.trans hi).symm i)
    change x i ∈ (if h ≤ rowOrder xs hi s i then ⊤ else ⊥ : Submodule E E) at hz
    rw [ite_eq_right (not_le.mpr hl),Submodule.mem_bot] at hz
    exact hz
  · intro hx i
    change x _ ∈ (if h ≤ rowOrder xs hi s (Fin.cast (C.card.trans hi) i)
      then ⊤ else ⊥ : Submodule E E)
    split
    · exact Submodule.mem_top
    · rename_i hn
      exact (Submodule.mem_bot E).mpr (hx _ (not_le.mp hn))

def inputAt (s : S) (h : ℕ) :
    active E (rowOrder xs hi s) h ≃ₗ[E] C.L (s,h) :=
  onLevel _ _ (C.openInput hi) (C.openInput_mem hi s h)

theorem run_output (x : Fin n → E) :
    List.ofFn (C.run hi ho x) = vals C.b (C.openInput hi x) := by
  have hh : C.b.length = m := C.output.length.trans ((List.length_map _).trans ho)
  unfold vals
  apply List.ext_getElem
  · simp [hh]
  · intro i hi' h'
    rw [List.getElem_ofFn,List.getElem_map]
    rfl

end Circuit

namespace Wired
variable (C : Wired E S xs ys d) (hi : xs.length = n) (ho : ys.length = m)

theorem wire_lift (s : S) (h : ℕ) :
    let W := active E (rowOrder xs hi s) h
    let ins := xs.map (fun p => scalar E p (s,h))
    let outs := ys.map (fun p => scalar E p (s,h))
    ∃ (cs : List (C.U →ₗ[E] E)) (R : Module.End E W),
      cs.length = outs.length ∧ (cs.zip outs).Perm (C.a.zip ins) ∧
      LinearMap.det R ^ 2 = 1 ∧ ∀ x : W, Leads
        (List.ofFn (C.toCircuit.run hi ho (R x).val))
        (vals cs (C.toCircuit.openInput hi x.val)) := by
  intro W ins outs
  obtain ⟨_,_,cs,D,hc,hp,hd,hl⟩ := C.triangular (s,h)
  let f := C.toCircuit.inputAt hi s h
  refine ⟨cs,Erdos137.Scalar.transport f D,hc,hp,by rw [transport_det,hd],?_⟩
  intro x
  have he := congrArg Subtype.val (transport_apply f D x)
  change C.toCircuit.openInput hi ((Erdos137.Scalar.transport f D) x).val = _ at he
  rw [Circuit.run_output,he]
  exact hl _

end Wired
end
end Erdos137.Scalar.Sink
