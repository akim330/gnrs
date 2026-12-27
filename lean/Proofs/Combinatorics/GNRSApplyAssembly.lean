import Proofs.Combinatorics.GNRSAssemblyTree
import Proofs.Combinatorics.GNRSChopGraph
import Proofs.Combinatorics.GNRSHereditary

/-!
# Applying assembly to an excluded-clique host

This is the last step of §11.5 of `Papers/gnrs-article.tex`. The
partition hypothesis of assembly follows in Lean for every new choice
of lengths. In particular, it is imposed only on the final graph.
The unweighted input still needed is a suitable tree of pieces with
cores supporting the uniform height estimate. We use the very same
`AssemblyTheorem` as the independent proof of §§7–8.
-/

noncomputable section
namespace GNRS
open SimpleGraph Problem Assembly Chop

universe u v
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {l : V → V → ℝ} {r k b n : ℕ} {β : ℝ}

/-- Put mass `2^(-r)` on every binary word of length `r`. A
single word favorable at `x` covers the full closed ball there.
The distribution does not depend on the point. -/
theorem Problem.Lengths.padding (hl : Lengths G l) (gc : G.Connected)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin r)) G) :
    Padding (distance G l) (alpha r) (prob r) := by
  intro R hR
  obtain ⟨L, diam, hit⟩ := hl.partition gc ex hR
  refine ⟨Word r, inferInstance, fun _ => prob r, L,
    fun _ => (prob_pos r).le, prob_total r, diam, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hit x
  refine ⟨{i}, by simp, ?_⟩
  intro j hj
  obtain rfl := Finset.mem_singleton.mp hj
  exact hi

/-- The assertion for a single parameter range. The constants are
independent of the size of the tree and of its pieces. We quantify
over positive lengths only after specifying every graph and piece. -/
theorem Assembly.AssemblyTheorem.on_pieces (assm : AssemblyTheorem.{u})
    (r k b : ℕ) (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      ¬ Minor (⊤ : SimpleGraph (Fin r)) G →
      ∀ (n : ℕ) (T : Decomposition G n) (P : Pieces T k), P.Cores b β → Prescribed G c := by
  obtain ⟨c, hc, hc', h⟩ := assm k b β (alpha r) (prob r) hb
    (alpha_pos r) (alpha_le r) (prob_pos r)
  refine ⟨c, hc, hc', ?_⟩
  intro V _ G gc ex n T P core
  exact ⟨gc, fun l hl => h V G gc n T P core l hl (hl.padding gc ex)⟩

/-- Use any description of the cores. An application must prove both
a structure theorem supplying this description and the height theorem
for the described cores, component by component. -/
theorem Assembly.AssemblyTheorem.on_class (assm : AssemblyTheorem.{u})
    (r k b : ℕ) (hb : 0 < β) (C : ∀ {W : Type u}, SimpleGraph W → Prop)
    (height : ∀ {W : Type u} [Fintype W] {F : SimpleGraph W}, C F → Componentwise F β)
    (structure_input : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}, G.Connected →
      ¬ Minor (⊤ : SimpleGraph (Fin r)) G →
      ∃ (n : ℕ) (T : Decomposition G n) (P : Pieces T k),
        ∀ i, ∃ Z : Set (T.bag i), Z.ncard ≤ b ∧ C ((P.piece i).induce Zᶜ)) :
    UniformHeight.{u} r := by
  classical
  obtain ⟨c, hc, hc', h⟩ := assm.on_pieces r k b hb
  refine ⟨c, hc, hc', ?_⟩
  intro V _ G gc ex
  obtain ⟨n, T, P, cores⟩ := structure_input gc ex
  apply h V G gc ex n T P
  intro i
  obtain ⟨Z, hz, hz'⟩ := cores i
  exact ⟨Z, hz, height hz'⟩

/-- For planar cores, no surface or terminal metric theorem is needed.
Isolated vertices and empty residual graphs are admitted. -/
theorem Problem.PlanarHeight.on_components (planar : PlanarHeight.{u}) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Trace.TwoExcluded G → Componentwise G β := by
  classical
  obtain ⟨β, hb, hb', h⟩ := planar
  refine ⟨β, hb, hb', ?_⟩
  intro V _ G ex C
  apply h _ _ C.connected_toSimpleGraph
  exact ⟨fun m => ex.1 (m.injective_map Subtype.val Subtype.val_injective (fun _ _ e => e)),
    fun m => ex.2 (m.injective_map Subtype.val Subtype.val_injective (fun _ _ e => e))⟩

#print axioms Problem.Lengths.padding
#print axioms Assembly.AssemblyTheorem.on_pieces
#print axioms Assembly.AssemblyTheorem.on_class
#print axioms Problem.PlanarHeight.on_components

end GNRS
