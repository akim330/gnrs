import Proofs.Combinatorics.GNRSRealSuppression

/-!
# Connected minor models and components

A connected graph can only be modeled in one component, even if
the branch sets fail to cover the host. After localizing a model
we can use the same clique bound in every component of an arbitrary
residual graph in §11 of `Papers/gnrs-article.tex`.
-/

noncomputable section
namespace GNRS.Problem.Minor
open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Connectedness within each branch and the edges between the
branches put all model vertices in one ambient component. -/
theorem in_component (hm : Minor H G) (hc : H.Connected) :
    ∃ C : G.ConnectedComponent, Minor H (G.induce C.supp) := by
  obtain ⟨B,conn,hd,ht⟩ := hm
  obtain ⟨o⟩ := hc.nonempty
  obtain ⟨x⟩ := (conn o).nonempty
  let C := G.connectedComponentMk x.val
  have within (i : W) (a b : B i) : G.Reachable a.val b.val :=
    ((conn i).preconnected a b).map (Embedding.induce (B i)).toHom
  have follow {i j : W} (p : H.Walk i j) (v : B i) (w : B j) : G.Reachable v.val w.val := by
    induction p with
    | nil => exact within _ v w
    | @cons i j k e _ ih =>
      obtain ⟨a,ha,b,hb,f⟩ := ht i j e
      exact (within _ v ⟨a,ha⟩).trans (f.reachable.trans (ih ⟨b,hb⟩ w))
  have mem (i : W) (v : B i) : v.val ∈ C.supp := by
    obtain ⟨p⟩ := hc.preconnected i o
    exact ConnectedComponent.sound (follow p v x)
  refine ⟨C, minor_of_images B conn ht (fun i v => ⟨v.val,mem i v⟩) ?_ ?_⟩
  · intro i j ne v w eq
    have h : v.val = w.val := congrArg Subtype.val eq
    exact Set.disjoint_left.mp (hd i j ne) v.property (h.symm ▸ w.property)
  · exact fun _ _ _ _ e _ => e

/-- The positivity condition matters for an empty ambient graph,
which has no components but always admits the empty minor. -/
theorem exclude_components {k : ℕ} (hk : 0 < k)
    (ex : ∀ C : G.ConnectedComponent, ¬ Minor (⊤ : SimpleGraph (Fin k)) (G.induce C.supp)) :
    ¬ Minor (⊤ : SimpleGraph (Fin k)) G := by
  intro hm
  have hc : (⊤ : SimpleGraph (Fin k)).Connected := by
    refine { preconnected := fun x y => ?_, nonempty := ⟨⟨0,hk⟩⟩ }
    by_cases eq : x = y
    · subst y
      exact .rfl
    · exact ((top_adj _ _).mpr eq).reachable
  obtain ⟨C,h⟩ := hm.in_component hc
  exact ex C h

#print axioms in_component
#print axioms exclude_components

end GNRS.Problem.Minor
