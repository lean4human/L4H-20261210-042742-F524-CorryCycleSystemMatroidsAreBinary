import Target



private lemma zmod2_eq_one_of_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

private lemma isCircuit_iff_matroid {α : Type*} {M : Matroid α} {C : Set α} :
    CorryConjecture62.IsCircuit M C ↔ M.IsCircuit C := by
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  constructor
  · rintro ⟨hCE, hdep, hmin⟩
    refine ⟨⟨hdep, hCE⟩, fun e he => hmin (C \ {e}) (Set.sdiff_singleton_ssubset.mpr he)⟩
  · rintro ⟨⟨hdep, hCE⟩, hmin⟩
    refine ⟨hCE, hdep, fun D hD => ?_⟩
    obtain ⟨e, heC, heD⟩ := Set.exists_of_ssubset hD
    exact (hmin e heC).subset (Set.subset_sdiff_singleton hD.subset heD)

private def NoU24 {α : Type*} (M : Matroid α) : Prop :=
  ∀ (I : Set α) (a b c d : α),
    M.Indep I → a ∈ M.E → b ∈ M.E → c ∈ M.E → d ∈ M.E →
    a ∉ I → b ∉ I → c ∉ I → d ∉ I →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    M.Indep (I ∪ {a, b}) → M.Indep (I ∪ {a, c}) → M.Indep (I ∪ {a, d}) →
    M.Indep (I ∪ {b, c}) → M.Indep (I ∪ {b, d}) → M.Indep (I ∪ {c, d}) →
    ¬ (¬ M.Indep (I ∪ {a, b, c}) ∧ ¬ M.Indep (I ∪ {a, b, d}) ∧
       ¬ M.Indep (I ∪ {a, c, d}) ∧ ¬ M.Indep (I ∪ {b, c, d}))

private lemma isCycle_subset_ground {α : Type*} {M : Matroid α} {C : Set α}
    (hC : CorryConjecture62.IsCycle M C) : C ⊆ M.E := by
  intro e he
  rcases hC e he with ⟨D, hD, heD, _⟩
  exact hD.1 heD

private lemma triple_eq_one_of_four {α : Type*} {a b c d x y z : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hx : x ∈ ({a, b, c, d} : Set α)) (hy : y ∈ ({a, b, c, d} : Set α))
    (hz : z ∈ ({a, b, c, d} : Set α)) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Set α) = {a, b, c} ∨ ({x, y, z} : Set α) = {a, b, d} ∨
    ({x, y, z} : Set α) = {a, c, d} ∨ ({x, y, z} : Set α) = {b, c, d} := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  by_cases ha : a = x ∨ a = y ∨ a = z
  · by_cases hb : b = x ∨ b = y ∨ b = z
    · by_cases hc : c = x ∨ c = y ∨ c = z
      · left; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind
      · right; left; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind
    · right; right; left; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind
  · right; right; right; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; grind

private lemma cycleSystem_noU24 {α : Type*} (M : Matroid α) (hfin : M.E.Finite)
    (F : Set (Set α)) (hF : CorryConjecture62.IsCycleSystem M F) :
    NoU24 M := by
  classical
  rcases hF with ⟨hFfin, ⟨B₀, hB₀, hFcard⟩, hFcyc, hFuu⟩
  have : Fintype M.E := hfin.fintype
  have : Fintype F := hFfin.fintype
  let ind : Set α → (M.E → ZMod 2) := fun C e => if e.1 ∈ C then 1 else 0
  have hspan_dep : ∀ (s : Finset F), s.Nonempty →
      ¬ M.Indep {e : α | ∃ he : e ∈ M.E, (∑ C ∈ s, ind C.1) ⟨e, he⟩ ≠ 0} := by
    intro s hs hind
    let S : Set (Set α) := (fun C : F => C.1) '' (s : Set F)
    have hSF : S ⊆ F := by
      rintro _ ⟨C, _, rfl⟩
      exact C.2
    have hSne : S.Nonempty := by
      rcases hs with ⟨C, hCs⟩
      exact ⟨C.1, C, hCs, rfl⟩
    have huu_dep := hFuu S hSF hSne
    apply huu_dep
    refine hind.subset ?_
    intro e he
    rcases he with ⟨C₀, ⟨hC₀S, heC₀⟩, huniq⟩
    have heE : e ∈ M.E := isCycle_subset_ground (hFcyc C₀ (hSF hC₀S)) heC₀
    refine ⟨heE, ?_⟩
    rcases hC₀S with ⟨C₁, hC₁s, rfl⟩
    rw [Finset.sum_apply, Finset.sum_eq_single C₁]
    · simp [ind, heC₀]
    · intro C₂ hC₂s hne
      have heC₂ : e ∉ C₂.1 := by
        intro hmem
        have heq : C₂.1 = C₁.1 := huniq C₂.1 ⟨⟨C₂, hC₂s, rfl⟩, hmem⟩
        exact hne (Subtype.ext heq)
      simp [ind, heC₂]
    · intro hnot
      exact absurd hC₁s hnot
  have hliF : LinearIndependent (ZMod 2) (fun C : F => ind C.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg C
    by_contra hC
    let s : Finset F := Finset.univ.filter (fun x => g x ≠ 0)
    have hs : s.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩⟩
    have hsum0 : ∑ x ∈ s, ind x.1 = 0 := by
      have h1 : ∑ x : F, g x • ind x.1 = ∑ x ∈ s, ind x.1 := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · apply Finset.sum_congr rfl
          intro x hx
          have hgx : g x ≠ 0 := (Finset.mem_filter.mp hx).2
          have hgx1 : g x = 1 := zmod2_eq_one_of_ne_zero (g x) hgx
          simp [hgx1]
        · intro x _ hx
          have hgx : g x = 0 := by
            by_contra hne
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [hgx]
      rw [← h1, hg]
    have hdep := hspan_dep s hs
    have hempty : {e : α | ∃ he : e ∈ M.E, (∑ x ∈ s, ind x.1) ⟨e, he⟩ ≠ 0} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_not]
      intro he
      exact congrFun hsum0 ⟨e, he⟩
    rw [hempty] at hdep
    exact hdep M.empty_indep
  let W : Submodule (ZMod 2) (M.E → ZMod 2) := Submodule.span (ZMod 2) (Set.range fun C : F => ind C.1)
  have hWdim : Module.finrank (ZMod 2) W = F.ncard := by
    rw [finrank_span_eq_card hliF, Set.ncard_eq_toFinset_card F hFfin, Set.Finite.card_toFinset]
  have hWdep : ∀ w : M.E → ZMod 2, w ∈ W → w ≠ 0 →
      ¬ M.Indep {e : α | ∃ he : e ∈ M.E, w ⟨e, he⟩ ≠ 0} := by
    intro w hw hw0
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨g, rfl⟩
    let s : Finset F := Finset.univ.filter (fun x => g x ≠ 0)
    have hs : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hw0
      apply Finset.sum_eq_zero
      intro x _
      have hgx : g x = 0 := by
        by_contra hne
        have : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hempty] at this
        exact Finset.notMem_empty _ this
      simp [hgx]
    have heq : ∑ x : F, g x • ind x.1 = ∑ x ∈ s, ind x.1 := by
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · apply Finset.sum_congr rfl
        intro x hx
        have hgx : g x ≠ 0 := (Finset.mem_filter.mp hx).2
        have hgx1 : g x = 1 := zmod2_eq_one_of_ne_zero (g x) hgx
        simp [hgx1]
      · intro x _ hx
        have hgx : g x = 0 := by
          by_contra hne
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [hgx]
    rw [heq]
    exact hspan_dep s hs
  let q : (M.E → ZMod 2) →ₗ[ZMod 2] ((M.E → ZMod 2) ⧸ W) := W.mkQ
  have hQdim : Module.finrank (ZMod 2) ((M.E → ZMod 2) ⧸ W) = B₀.ncard := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_pi, hWdim, hFcard] at hadd
    have hEcard : Fintype.card M.E = M.E.ncard := by
      rw [Set.ncard_eq_toFinset_card M.E hfin, Set.Finite.card_toFinset]
    have hBle : B₀.ncard ≤ M.E.ncard := Set.ncard_le_ncard hB₀.subset_ground hfin
    omega
  have hind_li : ∀ (I : Set α) (hI : M.Indep I),
      LinearIndependent (ZMod 2) (fun e : I => q (Pi.single ⟨e.1, hI.subset_ground e.2⟩ (1 : ZMod 2))) := by
    intro I hI
    have : Fintype I := (hfin.subset hI.subset_ground).fintype
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    by_contra hx
    let w : M.E → ZMod 2 := ∑ e : I, g e • Pi.single ⟨e.1, hI.subset_ground e.2⟩ (1 : ZMod 2)
    have hwW : w ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change q w = 0
      simpa [w, map_sum, map_smul] using hg
    have hw0 : w ≠ 0 := by
      intro h0
      have hxe := congrFun h0 ⟨x.1, hI.subset_ground x.2⟩
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Pi.zero_apply] at hxe
      rw [Finset.sum_eq_single x] at hxe
      · simp [hx] at hxe
      · intro y _ hyx
        have hne : (⟨x.1, hI.subset_ground x.2⟩ : M.E) ≠ ⟨y.1, hI.subset_ground y.2⟩ := by
          intro heq
          exact hyx (Subtype.ext (congrArg (Subtype.val : M.E → α) heq).symm)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ x) hnot
    have hdep := hWdep w hwW hw0
    apply hdep
    refine hI.subset ?_
    rintro e ⟨heE, hwe⟩
    by_contra heI
    apply hwe
    simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    apply Finset.sum_eq_zero
    intro y _
    have hne : e ≠ y.1 := fun h => heI (h ▸ y.2)
    simp [hne]
  intro I a b c d hI haE hbE hcE hdE haI hbI hcI hdI hab hac had hbc hbd hcd
    hIab hIac hIad hIbc hIbd hIcd ⟨hnabc, hnabd, hnacd, hnbcd⟩
  obtain ⟨B, hB, hIabB⟩ := hIab.exists_isBase_superset
  have hBfin : B.Finite := hfin.subset hB.subset_ground
  have hBcard : B.ncard = B₀.ncard := by
    have := hB.encard_eq_encard_of_isBase hB₀
    exact (Set.ncard_def B).symm ▸ (Set.ncard_def B₀).symm ▸ congrArg ENat.toNat this
  have haB : a ∈ B := hIabB (Or.inr (Or.inl rfl))
  have hbB : b ∈ B := hIabB (Or.inr (Or.inr rfl))
  have hcB : c ∉ B := fun hc => hnabc (hB.indep.subset (by
    intro x hx
    rcases hx with hxI | rfl | rfl | rfl
    · exact hIabB (Or.inl hxI)
    · exact haB
    · exact hbB
    · exact hc))
  have hdB : d ∉ B := fun hd => hnabd (hB.indep.subset (by
    intro x hx
    rcases hx with hxI | rfl | rfl | rfl
    · exact hIabB (Or.inl hxI)
    · exact haB
    · exact hbB
    · exact hd))
  let I' : Set α := B \ {a, b}
  have hI'ind : M.Indep I' := hB.indep.subset Set.sdiff_subset
  have hI'card : I'.ncard + 2 = B₀.ncard := by
    have hsub : ({a, b} : Set α) ⊆ B := by
      rintro x (rfl | rfl) <;> assumption
    have h2 : ({a, b} : Set α).ncard = 2 := Set.ncard_pair hab
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset hsub hBfin
    change (B \ {a, b}).ncard + 2 = B₀.ncard
    omega
  have hpair_ind : ∀ x y : α, x ∈ ({a, b, c, d} : Set α) → y ∈ ({a, b, c, d} : Set α) → x ≠ y →
      M.Indep (I' ∪ {x, y}) := by
    intro x y hx hy hxy
    have hIxy : M.Indep (I ∪ {x, y}) := by
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxy
        | exact hIab
        | exact hIac
        | exact hIad
        | exact hIbc
        | exact hIbd
        | exact hIcd
        | (rw [Set.pair_comm]; assumption)
    have hcl_mem : ∀ z : α, z ∈ ({a, b, c, d} : Set α) → z ∈ M.closure (I ∪ {x, y}) := by
      intro z hz
      by_cases hzx : z = x
      · subst hzx; exact M.subset_closure _ hIxy.subset_ground (Or.inr (Or.inl rfl))
      · by_cases hzy : z = y
        · subst hzy; exact M.subset_closure _ hIxy.subset_ground (Or.inr (Or.inr rfl))
        · have hdep3 : ¬ M.Indep (insert z (I ∪ {x, y})) := by
            have heq3 : insert z (I ∪ {x, y}) = I ∪ {x, y, z} := by
              ext w; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; tauto
            rw [heq3]
            rcases triple_eq_one_of_four hab hac had hbc hbd hcd hx hy hz hxy (Ne.symm hzx) (Ne.symm hzy) with h3 | h3 | h3 | h3
            · rw [h3]; exact hnabc
            · rw [h3]; exact hnabd
            · rw [h3]; exact hnacd
            · rw [h3]; exact hnbcd
          have hzE : z ∈ M.E := by
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          have hnot := hIxy.insert_indep_iff.not.mp hdep3
          by_contra hcl
          exact hnot (Or.inl ⟨hzE, hcl⟩)
    have hBsub : B ⊆ M.closure (I' ∪ {x, y}) := by
      intro w hw
      by_cases hwab : w = a ∨ w = b
      · refine M.closure_subset_closure ?_ (hcl_mem w (by rcases hwab with rfl | rfl <;> simp))
        intro u hu
        rcases hu with huI | rfl | rfl
        · exact Or.inl ⟨hIabB (Or.inl huI), by rintro (rfl | rfl); exact haI huI; exact hbI huI⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact M.subset_closure _ (Set.union_subset hI'ind.subset_ground (by
          rintro u (rfl | rfl)
          · rcases hx with rfl | rfl | rfl | rfl <;> assumption
          · rcases hy with rfl | rfl | rfl | rfl <;> assumption)) (Or.inl ⟨hw, hwab⟩)
    have hI'xyE : I' ∪ {x, y} ⊆ M.E := Set.union_subset hI'ind.subset_ground (by
      rintro u (rfl | rfl)
      · rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · rcases hy with rfl | rfl | rfl | rfl <;> assumption)
    have hspan : M.Spanning (I' ∪ {x, y}) := by
      rw [Matroid.spanning_iff_closure_eq hI'xyE]
      refine Set.Subset.antisymm (M.closure_subset_ground _) ?_
      rw [← hB.closure_eq]
      exact M.closure_subset_closure_of_subset_closure hBsub
    obtain ⟨B₂, hB₂, hB₂sub⟩ := hspan.exists_isBase_subset
    have hB₂card : B₂.ncard = B.ncard := by
      have := hB₂.encard_eq_encard_of_isBase hB
      exact (Set.ncard_def B₂).symm ▸ (Set.ncard_def B).symm ▸ congrArg ENat.toNat this
    have hle : (I' ∪ {x, y}).ncard ≤ B₂.ncard := by
      have h1 : (I' ∪ {x, y}).ncard ≤ I'.ncard + ({x, y} : Set α).ncard :=
        Set.ncard_union_le I' {x, y}
      have h2 : ({x, y} : Set α).ncard = 2 := Set.ncard_pair hxy
      omega
    have heq : B₂ = I' ∪ {x, y} :=
      Set.eq_of_subset_of_ncard_le hB₂sub hle (hfin.subset hspan.subset_ground)
    rw [← heq]
    exact hB₂.indep
  have : Fintype I' := (hfin.subset hI'ind.subset_ground).fintype
  let U : Submodule (ZMod 2) ((M.E → ZMod 2) ⧸ W) :=
    Submodule.span (ZMod 2) (Set.range fun e : I' => q (Pi.single ⟨e.1, hI'ind.subset_ground e.2⟩ 1))
  have hUdim : Module.finrank (ZMod 2) U = I'.ncard := by
    rw [finrank_span_eq_card (hind_li I' hI'ind), Set.ncard_eq_toFinset_card I' (hfin.subset hI'ind.subset_ground), Set.Finite.card_toFinset]
  let Q₂ := ((M.E → ZMod 2) ⧸ W) ⧸ U
  have : Fintype Q₂ := Fintype.ofFinite Q₂
  have hQ₂dim : Module.finrank (ZMod 2) Q₂ = 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank U
    change Module.finrank (ZMod 2) Q₂ + Module.finrank (ZMod 2) U =
      Module.finrank (ZMod 2) ((M.E → ZMod 2) ⧸ W) at hadd
    rw [hQdim, hUdim] at hadd
    omega
  have hQ₂card : Fintype.card Q₂ = 4 := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := Q₂)
    rw [ZMod.card, hQ₂dim] at hcard
    exact hcard
  let img : (x : α) → x ∈ M.E → Q₂ := fun x hx => U.mkQ (q (Pi.single ⟨x, hx⟩ (1 : ZMod 2)))
  have hnotI' : ∀ x : α, x ∈ ({a, b, c, d} : Set α) → x ∉ I' := by
    intro x hx hxI'
    rcases hx with rfl | rfl | rfl | rfl
    · exact hxI'.2 (Or.inl rfl)
    · exact hxI'.2 (Or.inr rfl)
    · exact hcB hxI'.1
    · exact hdB hxI'.1
  have himg_ne0 : ∀ (x : α) (hx : x ∈ ({a, b, c, d} : Set α)) (hxE : x ∈ M.E),
      img x hxE ≠ 0 := by
    intro x hx hxE h0
    have hmemU : q (Pi.single ⟨x, hxE⟩ (1 : ZMod 2)) ∈ U :=
      (Submodule.Quotient.mk_eq_zero U).mp h0
    rw [Submodule.mem_span_range_iff_exists_fun] at hmemU
    rcases hmemU with ⟨g, hg⟩
    have hIx : M.Indep (insert x I') := by
      have ⟨y, hy, hxy⟩ : ∃ y ∈ ({a, b, c, d} : Set α), x ≠ y := by
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨b, by simp, hab⟩
        · exact ⟨a, by simp, hab.symm⟩
        · exact ⟨a, by simp, hac.symm⟩
        · exact ⟨a, by simp, had.symm⟩
      exact (hpair_ind x y hx hy hxy).subset (by intro w hw; rcases hw with rfl | hw; exact Or.inr (Or.inl rfl); exact Or.inl hw)
    have hli := hind_li (insert x I') hIx
    have : Fintype ↥(insert x I') := (hfin.subset hIx.subset_ground).fintype
    have hli' := Fintype.linearIndependent_iff.mp hli
    let f : ↥(insert x I') → ZMod 2 := fun u =>
      if h : u.1 = x then 1 else if hu : u.1 ∈ I' then g ⟨u.1, hu⟩ else 0
    have hfsum : ∑ u : ↥(insert x I'), f u • q (Pi.single ⟨u.1, hIx.subset_ground u.2⟩ (1 : ZMod 2)) = 0 := by
      have hx_in : (⟨x, Set.mem_insert x I'⟩ : ↥(insert x I')) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hx_in]
      have h1 : f ⟨x, Set.mem_insert x I'⟩ • q (Pi.single ⟨x, hIx.subset_ground (Set.mem_insert x I')⟩ (1 : ZMod 2)) =
          q (Pi.single ⟨x, hxE⟩ (1 : ZMod 2)) := by
        simp [f]
      rw [h1]
      have h2 : ∑ u ∈ Finset.univ.erase ⟨x, Set.mem_insert x I'⟩,
          f u • q (Pi.single ⟨u.1, hIx.subset_ground u.2⟩ (1 : ZMod 2)) =
          ∑ u : I', g u • q (Pi.single ⟨u.1, hI'ind.subset_ground u.2⟩ (1 : ZMod 2)) := by
        refine Finset.sum_bij (fun u hu => ⟨u.1, by
          have hne : u.1 ≠ x := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
          exact (Set.mem_insert_iff.mp u.2).resolve_left hne⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (Subtype.val : I' → α) h)
        · intro v _
          refine ⟨⟨v.1, Set.mem_insert_of_mem x v.2⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
          intro h
          have hvx : v.1 = x := congrArg Subtype.val h
          exact hnotI' x hx (hvx ▸ v.2)
        · intro u hu
          have hne : u.1 ≠ x := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
          have huI' : u.1 ∈ I' := (Set.mem_insert_iff.mp u.2).resolve_left hne
          simp [f, hne, huI']
      rw [h2, hg]
      rw [← two_smul (ZMod 2), (by decide : (2 : ZMod 2) = 0), zero_smul]
    have hfx := hli' f hfsum ⟨x, Set.mem_insert x I'⟩
    simp [f] at hfx
  have himg_ne : ∀ (x y : α) (hx : x ∈ ({a, b, c, d} : Set α)) (hy : y ∈ ({a, b, c, d} : Set α))
      (hxE : x ∈ M.E) (hyE : y ∈ M.E), x ≠ y → img x hxE ≠ img y hyE := by
    intro x y hx hy hxE hyE hxy heq
    have hdiff0 : img x hxE + img y hyE = 0 := by
      rw [heq]
      rw [← two_smul (ZMod 2), (by decide : (2 : ZMod 2) = 0), zero_smul]
    have hmemU : q (Pi.single ⟨x, hxE⟩ (1 : ZMod 2)) + q (Pi.single ⟨y, hyE⟩ (1 : ZMod 2)) ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero U]
      simpa [img, map_add] using hdiff0
    rw [Submodule.mem_span_range_iff_exists_fun] at hmemU
    rcases hmemU with ⟨g, hg⟩
    have hIxy := hpair_ind x y hx hy hxy
    have hli := hind_li (I' ∪ {x, y}) hIxy
    have : Fintype ↥(I' ∪ {x, y}) := (hfin.subset hIxy.subset_ground).fintype
    have hli' := Fintype.linearIndependent_iff.mp hli
    let f : ↥(I' ∪ {x, y}) → ZMod 2 := fun u =>
      if u.1 = x ∨ u.1 = y then 1 else if hu : u.1 ∈ I' then g ⟨u.1, hu⟩ else 0
    have hfsum : ∑ u : ↥(I' ∪ {x, y}), f u • q (Pi.single ⟨u.1, hIxy.subset_ground u.2⟩ (1 : ZMod 2)) = 0 := by
      let ux : ↥(I' ∪ {x, y}) := ⟨x, Or.inr (Or.inl rfl)⟩
      let uy : ↥(I' ∪ {x, y}) := ⟨y, Or.inr (Or.inr rfl)⟩
      have huxy : ux ≠ uy := fun h => hxy (congrArg Subtype.val h)
      have hsum_split : ∑ u : ↥(I' ∪ {x, y}), f u • q (Pi.single ⟨u.1, hIxy.subset_ground u.2⟩ (1 : ZMod 2)) =
          q (Pi.single ⟨x, hxE⟩ 1) + q (Pi.single ⟨y, hyE⟩ 1) +
          ∑ u : I', g u • q (Pi.single ⟨u.1, hI'ind.subset_ground u.2⟩ 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ux)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huxy.symm, Finset.mem_univ uy⟩)]
        have hfx1 : f ux = 1 := by simp [f, ux]
        have hfy1 : f uy = 1 := by simp [f, uy]
        rw [hfx1, hfy1, one_smul, one_smul, ← add_assoc]
        congr 1
        refine Finset.sum_bij (fun u hu => ⟨u.1, by
          have hne_y : u.1 ≠ y := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
          have hne_x : u.1 ≠ x := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Subtype.ext h)
          rcases u.2 with huI' | hux | huy
          · exact huI'
          · exact absurd hux hne_x
          · exact absurd huy hne_y⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (Subtype.val : I' → α) h)
        · intro v _
          refine ⟨⟨v.1, Or.inl v.2⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, rfl⟩
          · intro h; have hvy : v.1 = y := congrArg Subtype.val h; exact hnotI' y hy (hvy ▸ v.2)
          · intro h; have hvx : v.1 = x := congrArg Subtype.val h; exact hnotI' x hx (hvx ▸ v.2)
        · intro u hu
          have hne_y : u.1 ≠ y := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
          have hne_x : u.1 ≠ x := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Subtype.ext h)
          have huI' : u.1 ∈ I' := by
            rcases u.2 with huI' | hux | huy
            · exact huI'
            · exact absurd hux hne_x
            · exact absurd huy hne_y
          simp [f, hne_x, hne_y, huI']
      rw [hsum_split, hg]
      rw [← two_smul (ZMod 2), (by decide : (2 : ZMod 2) = 0), zero_smul]
    have hfx := hli' f hfsum ⟨x, Or.inr (Or.inl rfl)⟩
    simp [f] at hfx
  let S5 : Finset Q₂ := {0, img a haE, img b hbE, img c hcE, img d hdE}
  have h5 : S5.card = 5 := by
    have ha0 := (himg_ne0 a (by simp) haE).symm
    have hb0 := (himg_ne0 b (by simp) hbE).symm
    have hc0 := (himg_ne0 c (by simp) hcE).symm
    have hd0 := (himg_ne0 d (by simp) hdE).symm
    have hab' := himg_ne a b (by simp) (by simp) haE hbE hab
    have hac' := himg_ne a c (by simp) (by simp) haE hcE hac
    have had' := himg_ne a d (by simp) (by simp) haE hdE had
    have hbc' := himg_ne b c (by simp) (by simp) hbE hcE hbc
    have hbd' := himg_ne b d (by simp) (by simp) hbE hdE hbd
    have hcd' := himg_ne c d (by simp) (by simp) hcE hdE hcd
    simp [S5, ha0, hb0, hc0, hd0, hab', hac', had', hbc', hbd', hcd']
  have hle4 : S5.card ≤ Fintype.card Q₂ := Finset.card_le_univ S5
  omega


private lemma even_ncard_zmod2 {α : Type*} {s : Set α} (hs : s.Finite)
    (heven : Even s.ncard) : (∑ _ ∈ hs.toFinset, (1 : ZMod 2)) = 0 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card s hs]
  rcases heven with ⟨k, hk⟩
  rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma evenInter_isBinary {α : Type*} (M : Matroid α) (hfin : M.E.Finite)
    (heven : ∀ C K : Set α, M.IsCircuit C → M.IsCocircuit K → Even (C ∩ K).ncard) :
    CorryConjecture62.IsBinary M := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBfin : B.Finite := hfin.subset hB.subset_ground
  have : Fintype B := hBfin.fintype
  let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let D : B → Set α := fun b => M.E \ M.closure (B \ {b.1})
  have hD_coc : ∀ b : B, M.IsCocircuit (D b) := fun b =>
    hB.compl_closure_sdiff_singleton_isCocircuit b.2
  have hD_inter_B : ∀ b b' : B, b'.1 ∈ D b ↔ b' = b := by
    intro b b'
    constructor
    · intro hmem
      by_contra hne
      have hb' : b'.1 ∈ B \ {b.1} := ⟨b'.2, fun h => hne (Subtype.ext h)⟩
      exact hmem.2 (M.subset_closure _ (Set.sdiff_subset.trans hB.subset_ground) hb')
    · rintro rfl
      refine ⟨hB.subset_ground b'.2, ?_⟩
      intro hcl
      have hind := hB.indep
      have hnot := (hind.subset Set.sdiff_subset).insert_indep_iff.mp (by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem b'.2]; exact hind)
      rcases hnot with ⟨_, hnotcl⟩ | hmem
      · exact hnotcl hcl
      · exact hmem.2 rfl
  let v : α → (Fin (Fintype.card B) → ZMod 2) := fun x i =>
    if x ∈ D (eB.symm i) then 1 else 0
  refine ⟨Fintype.card B, v, fun I hIE => ?_⟩
  have hIfin : I.Finite := hfin.subset hIE
  have : Fintype I := hIfin.fintype
  constructor
  · intro hI
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    by_contra hgx
    let S : Set α := {y | ∃ hy : y ∈ I, g ⟨y, hy⟩ ≠ 0}
    have hSI : S ⊆ I := by rintro y ⟨hy, _⟩; exact hy
    have hSfin : S.Finite := hIfin.subset hSI
    have hxS : x.1 ∈ S := ⟨x.2, hgx⟩
    have hvsum : ∀ b : B, (∑ y ∈ hSfin.toFinset, if y ∈ D b then (1 : ZMod 2) else 0) = 0 := by
      intro b
      have hgi := congrFun hg (eB b)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
        Equiv.symm_apply_apply] at hgi
      trans (∑ x : I, g x * if x.1 ∈ D b then (1 : ZMod 2) else 0)
      swap
      · exact hgi
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun u : I => g u ≠ 0)) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
        · intro u hu
          exact hSfin.mem_toFinset.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩
        · intro u1 _ u2 _ h; exact Subtype.ext h
        · intro y hy
          rcases hSfin.mem_toFinset.mp hy with ⟨hyI, hgy⟩
          exact ⟨⟨y, hyI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgy⟩, rfl⟩
        · intro u hu
          have hgu : g u = 1 := zmod2_eq_one_of_ne_zero (g u) (Finset.mem_filter.mp hu).2
          by_cases hdb : u.1 ∈ D b <;> simp [hdb, hgu]
      · intro u _ hu
        have hgu : g u = 0 := by
          by_contra hne
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [hgu]
    obtain ⟨B', hB', hIB'⟩ := hI.exists_isBase_superset
    let D' : Set α := M.E \ M.closure (B' \ {x.1})
    have hD'_coc : M.IsCocircuit D' := hB'.compl_closure_sdiff_singleton_isCocircuit (hIB' x.2)
    have hD'_inter_S : S ∩ D' = {x.1} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hyS, hyD'⟩
        by_contra hne
        have hyB' : y ∈ B' \ {x.1} := ⟨hIB' (hSI hyS), hne⟩
        exact hyD'.2 (M.subset_closure _ (Set.sdiff_subset.trans hB'.subset_ground) hyB')
      · rintro rfl
        refine ⟨hxS, hIE x.2, ?_⟩
        intro hcl
        have hnot := (hB'.indep.subset Set.sdiff_subset).insert_indep_iff.mp (by
          rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (hIB' x.2)]; exact hB'.indep)
        rcases hnot with ⟨_, hnotcl⟩ | hmem
        · exact hnotcl hcl
        · exact hmem.2 rfl
    have hfund : ∀ y ∈ S \ B, M.IsCircuit (M.fundCircuit y B) ∧
        (∀ b : B, b.1 ∈ M.fundCircuit y B ↔ y ∈ D b) := by
      intro y ⟨hyS, hyB⟩
      have hyE : y ∈ M.E := hIE (hSI hyS)
      have hC : M.IsCircuit (M.fundCircuit y B) := hB.indep.fundCircuit_isCircuit (by
        rw [hB.closure_eq]; exact hyE) hyB
      refine ⟨hC, fun b => ?_⟩
      constructor
      · intro hbC
        refine ⟨hyE, ?_⟩
        intro hcl
        have huniq := hB.indep.subset (Set.sdiff_subset (t := {b.1}))
        have hC2 := huniq.fundCircuit_isCircuit hcl (fun hm => hyB hm.1)
        have hsub2 : M.fundCircuit y (B \ {b.1}) ⊆ insert y B :=
          (M.fundCircuit_subset_insert y (B \ {b.1})).trans (Set.insert_subset_insert Set.sdiff_subset)
        have heqC : M.fundCircuit y (B \ {b.1}) = M.fundCircuit y B :=
          hC2.eq_fundCircuit_of_subset hB.indep hsub2
        exact (M.fundCircuit_subset_insert y (B \ {b.1}) (heqC.symm ▸ hbC)).elim
          (fun h => hyB (h ▸ b.2)) (fun h => h.2 rfl)
      · intro hyD
        by_contra hbC
        have hsub : M.fundCircuit y B ⊆ insert y (B \ {b.1}) := by
          intro z hz
          by_cases hzy : z = y
          · exact Or.inl hzy
          · exact Or.inr ⟨(M.fundCircuit_subset_insert y B hz).resolve_left hzy, fun h => hbC (h ▸ hz)⟩
        have hdep : ¬ M.Indep (insert y (B \ {b.1})) := fun h => hC.dep.not_indep (h.subset hsub)
        have hcl : y ∈ M.closure (B \ {b.1}) := by
          have hnot := (hB.indep.subset Set.sdiff_subset).insert_indep_iff.not.mp hdep
          by_contra hnc
          exact hnot (Or.inl ⟨hyE, hnc⟩)
        exact hyD.2 hcl
    have hSB_fin : (S \ B).Finite := hSfin.subset Set.sdiff_subset
    have h0_eq : (∑ y ∈ hSB_fin.toFinset,
        ((if y ∈ D' then (1 : ZMod 2) else 0) +
          ∑ b : B, if b.1 ∈ D' ∧ y ∈ D b then (1 : ZMod 2) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have hySB : y ∈ S \ B := hSB_fin.mem_toFinset.mp hy
      obtain ⟨hCy, hCy_b⟩ := hfund y hySB
      have hCyD'fin : (M.fundCircuit y B ∩ D').Finite :=
        (hfin.subset hCy.subset_ground).subset Set.inter_subset_left
      have hev := even_ncard_zmod2 hCyD'fin (heven _ _ hCy hD'_coc)
      trans (∑ _ ∈ hCyD'fin.toFinset, (1 : ZMod 2))
      swap
      · exact hev
      have hyCy : y ∈ M.fundCircuit y B := M.mem_fundCircuit y B
      have hsplit : (∑ _ ∈ hCyD'fin.toFinset, (1 : ZMod 2)) =
          (if y ∈ D' then (1 : ZMod 2) else 0) +
          (∑ b : B, if b.1 ∈ D' ∧ b.1 ∈ M.fundCircuit y B then (1 : ZMod 2) else 0) := by
        have hpart : hCyD'fin.toFinset =
            (if y ∈ D' then {y} else ∅) ∪
            (Finset.univ.filter (fun b : B => b.1 ∈ D' ∧ b.1 ∈ M.fundCircuit y B)).image Subtype.val := by
          ext z
          simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Finset.mem_union,
            Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hzy : z = y
          · subst hzy
            by_cases hyD' : z ∈ D' <;> simp [hyCy, hyD', hySB.2]
          · constructor
            · rintro ⟨hzC, hzD'⟩
              right
              have hzB : z ∈ B := (M.fundCircuit_subset_insert y B hzC).resolve_left hzy
              exact ⟨⟨z, hzB⟩, ⟨hzD', hzC⟩, rfl⟩
            · rintro (hz1 | ⟨b, ⟨hbD', hbC⟩, rfl⟩)
              · by_cases hyD' : y ∈ D' <;> simp [hyD', hzy] at hz1
              · exact ⟨hbC, hbD'⟩
        have hdisj : Disjoint (if y ∈ D' then ({y} : Finset α) else ∅)
            ((Finset.univ.filter (fun b : B => b.1 ∈ D' ∧ b.1 ∈ M.fundCircuit y B)).image Subtype.val) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          rcases Finset.mem_image.mp hz2 with ⟨b, _, rfl⟩
          by_cases hyD' : y ∈ D' <;> simp [hyD'] at hz1
          exact hySB.2 (hz1 ▸ b.2)
        rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        congr 1
        · by_cases hyD' : y ∈ D' <;> simp [hyD']
        · rw [Finset.sum_filter]
      rw [hsplit]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      simp [hCy_b b]
    have hswap : (∑ y ∈ hSB_fin.toFinset, ∑ b : B, if b.1 ∈ D' ∧ y ∈ D b then (1 : ZMod 2) else 0) =
        ∑ b : B, if b.1 ∈ D' ∧ b.1 ∈ S then (1 : ZMod 2) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hbD' : b.1 ∈ D'
      · simp only [hbD', true_and]
        have htot := hvsum b
        have hpart : hSfin.toFinset = hSB_fin.toFinset ∪ (hSfin.toFinset.filter (fun y => y ∈ B)) := by
          ext y
          simp only [Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_filter, Set.mem_sdiff]
          tauto
        have hdisj : Disjoint hSB_fin.toFinset (hSfin.toFinset.filter (fun y => y ∈ B)) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (hSB_fin.mem_toFinset.mp hy1).2 (Finset.mem_filter.mp hy2).2
        rw [hpart, Finset.sum_union hdisj] at htot
        have hBpart : (∑ y ∈ hSfin.toFinset.filter (fun y => y ∈ B), if y ∈ D b then (1 : ZMod 2) else 0) =
            if b.1 ∈ S then (1 : ZMod 2) else 0 := by
          by_cases hbS : b.1 ∈ S
          · rw [Finset.sum_eq_single b.1]
            · simp [hbS, (hD_inter_B b b).mpr rfl]
            · intro y hy hne
              have hyB : y ∈ B := (Finset.mem_filter.mp hy).2
              have hnotD : y ∉ D b := fun h => hne (congrArg Subtype.val ((hD_inter_B b ⟨y, hyB⟩).mp h))
              simp [hnotD]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr hbS, b.2⟩) hnot
          · simp only [hbS, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro y hy
            have hyS : y ∈ S := hSfin.mem_toFinset.mp (Finset.mem_filter.mp hy).1
            have hyB : y ∈ B := (Finset.mem_filter.mp hy).2
            have hnotD : y ∉ D b := fun h => hbS ((congrArg Subtype.val ((hD_inter_B b ⟨y, hyB⟩).mp h)) ▸ hyS)
            simp [hnotD]
        rw [hBpart] at htot
        have heq := eq_neg_of_add_eq_zero_left htot
        simpa using heq
      · simp [hbD']
    rw [Finset.sum_add_distrib, hswap] at h0_eq
    have htotal1 : (∑ y ∈ hSB_fin.toFinset, if y ∈ D' then (1 : ZMod 2) else 0) +
        (∑ b : B, if b.1 ∈ D' ∧ b.1 ∈ S then (1 : ZMod 2) else 0) = 1 := by
      have hSD' : (S ∩ D').Finite := hSfin.subset Set.inter_subset_left
      have h1 : (∑ _ ∈ hSD'.toFinset, (1 : ZMod 2)) = 1 := by
        have : hSD'.toFinset = {x.1} := by
          ext y; simp [hD'_inter_S]
        rw [this]; simp
      trans (∑ _ ∈ hSD'.toFinset, (1 : ZMod 2))
      swap
      · exact h1
      have hpart : hSD'.toFinset =
          (hSB_fin.toFinset.filter (fun y => y ∈ D')) ∪
          (Finset.univ.filter (fun b : B => b.1 ∈ D' ∧ b.1 ∈ S)).image Subtype.val := by
        ext y
        simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Finset.mem_union,
          Finset.mem_filter, Set.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
        by_cases hyB : y ∈ B
        · constructor
          · rintro ⟨hyS, hyD'⟩; right; exact ⟨⟨y, hyB⟩, ⟨hyD', hyS⟩, rfl⟩
          · rintro (⟨⟨_, hnot⟩, _⟩ | ⟨b, ⟨hbD', hbS⟩, rfl⟩)
            · exact absurd hyB hnot
            · exact ⟨hbS, hbD'⟩
        · constructor
          · rintro ⟨hyS, hyD'⟩; left; exact ⟨⟨hyS, hyB⟩, hyD'⟩
          · rintro (⟨⟨hyS, _⟩, hyD'⟩ | ⟨b, _, rfl⟩)
            · exact ⟨hyS, hyD'⟩
            · exact absurd b.2 hyB
      have hdisj : Disjoint (hSB_fin.toFinset.filter (fun y => y ∈ D'))
          ((Finset.univ.filter (fun b : B => b.1 ∈ D' ∧ b.1 ∈ S)).image Subtype.val) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨b, _, rfl⟩
        exact (hSB_fin.mem_toFinset.mp (Finset.mem_filter.mp hy1).1).2 b.2
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h),
        Finset.sum_filter, Finset.sum_filter]
    rw [htotal1] at h0_eq
    exact one_ne_zero h0_eq
  · intro hli
    by_contra hdep
    have : M.Finite := ⟨hfin⟩
    obtain ⟨C, hCI, hC⟩ := Matroid.Dep.exists_isCircuit_subset (M := M) ⟨hdep, hIE⟩
    have hCfin : C.Finite := hIfin.subset hCI
    have hlin := Fintype.linearIndependent_iff.mp hli
    let g : I → ZMod 2 := fun u => if u.1 ∈ C then 1 else 0
    have hsum : ∑ u : I, g u • v u.1 = 0 := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g, v]
      let b := eB.symm i
      have hCDfin : (C ∩ D b).Finite := hCfin.subset Set.inter_subset_left
      have heq : (∑ u : I, (if u.1 ∈ C then (1 : ZMod 2) else 0) * (if u.1 ∈ D b then 1 else 0)) =
          ∑ _ ∈ hCDfin.toFinset, (1 : ZMod 2) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun u : I => u.1 ∈ C ∧ u.1 ∈ D b)) (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
          · intro u hu; exact hCDfin.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
          · intro u1 _ u2 _ h; exact Subtype.ext h
          · intro y hy
            have ⟨hyC, hyD⟩ := hCDfin.mem_toFinset.mp hy
            exact ⟨⟨y, hCI hyC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC, hyD⟩, rfl⟩
          · intro u hu
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
            simp [h1, h2]
        · intro u _ hu
          have hnot : ¬ (u.1 ∈ C ∧ u.1 ∈ D b) := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          by_cases h1 : u.1 ∈ C <;> by_cases h2 : u.1 ∈ D b <;> simp_all
      rw [heq]
      exact even_ncard_zmod2 hCDfin (heven C (D b) hC (hD_coc b))
    obtain ⟨c, hcC⟩ := hC.nonempty
    have hgc := hlin g hsum ⟨c, hCI hcC⟩
    simp [g, hcC] at hgc


private lemma noU24_delete {α : Type*} {M : Matroid α} (hno : NoU24 M) (D : Set α) :
    NoU24 (M.delete D) := by
  intro I a b c d hI haE hbE hcE hdE haI hbI hcI hdI hab hac had hbc hbd hcd
    hIab hIac hIad hIbc hIbd hIcd ⟨hnabc, hnabd, hnacd, hnbcd⟩
  rw [Matroid.delete_indep_iff] at hI hIab hIac hIad hIbc hIbd hIcd
  have hdisj : ∀ x y z : α, x ∈ (M.delete D).E → y ∈ (M.delete D).E → z ∈ (M.delete D).E →
      Disjoint (I ∪ {x, y, z}) D := by
    intro x y z hx hy hz
    rw [Set.disjoint_left]
    intro w hw hwD
    rcases hw with hwI | rfl | rfl | rfl
    · exact Set.disjoint_left.mp hI.2 hwI hwD
    · exact hx.2 hwD
    · exact hy.2 hwD
    · exact hz.2 hwD
  exact hno I a b c d hI.1 haE.1 hbE.1 hcE.1 hdE.1 haI hbI hcI hdI hab hac had hbc hbd hcd
    hIab.1 hIac.1 hIad.1 hIbc.1 hIbd.1 hIcd.1
    ⟨fun h => hnabc (Matroid.delete_indep_iff.mpr ⟨h, hdisj a b c haE hbE hcE⟩),
     fun h => hnabd (Matroid.delete_indep_iff.mpr ⟨h, hdisj a b d haE hbE hdE⟩),
     fun h => hnacd (Matroid.delete_indep_iff.mpr ⟨h, hdisj a c d haE hcE hdE⟩),
     fun h => hnbcd (Matroid.delete_indep_iff.mpr ⟨h, hdisj b c d hbE hcE hdE⟩)⟩

private lemma noU24_contractElem {α : Type*} {M : Matroid α} (hno : NoU24 M) (e : α) :
    NoU24 (M.contract {e}) := by
  by_cases he : M.IsNonloop e
  · intro I a b c d hI haE hbE hcE hdE haI hbI hcI hdI hab hac had hbc hbd hcd
      hIab hIac hIad hIbc hIbd hIcd ⟨hnabc, hnabd, hnacd, hnbcd⟩
    rw [he.contractElem_indep_iff] at hI hIab hIac hIad hIbc hIbd hIcd
    have hae : a ≠ e := haE.2
    have hbe : b ≠ e := hbE.2
    have hce : c ≠ e := hcE.2
    have hde : d ≠ e := hdE.2
    have hins : ∀ S : Set α, insert e (I ∪ S) = insert e I ∪ S := fun S => by
      ext w; simp [or_assoc]
    rw [hins] at hIab hIac hIad hIbc hIbd hIcd
    have hnot : ∀ x y z : α, x ≠ e → y ≠ e → z ≠ e →
        ¬ (M.contract {e}).Indep (I ∪ {x, y, z}) → ¬ M.Indep (insert e I ∪ {x, y, z}) := by
      intro x y z hxe hye hze hdep hind
      apply hdep
      rw [he.contractElem_indep_iff]
      refine ⟨?_, ?_⟩
      · rintro (heI | rfl | rfl | rfl)
        · exact hI.1 heI
        · exact hxe rfl
        · exact hye rfl
        · exact hze rfl
      · rw [hins]; exact hind
    exact hno (insert e I) a b c d hI.2 haE.1 hbE.1 hcE.1 hdE.1
      (fun h => h.elim hae haI) (fun h => h.elim hbe hbI)
      (fun h => h.elim hce hcI) (fun h => h.elim hde hdI)
      hab hac had hbc hbd hcd hIab.2 hIac.2 hIad.2 hIbc.2 hIbd.2 hIcd.2
      ⟨hnot a b c hae hbe hce hnabc, hnot a b d hae hbe hde hnabd,
       hnot a c d hae hce hde hnacd, hnot b c d hbe hce hde hnbcd⟩
  · have heq : M.contract {e} = M.delete {e} := by
      by_cases heE : e ∈ M.E
      · have hloop : M.IsLoop e := (Matroid.not_isNonloop_iff heE).mp he
        exact Matroid.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr hloop)
      · rw [Matroid.contract_eq_self_iff.mpr (Set.disjoint_singleton_left.mpr heE),
            Matroid.delete_eq_self_iff.mpr (Set.disjoint_singleton_left.mpr heE)]
    rw [heq]
    exact noU24_delete hno {e}

private def evalVecLin {α : Type*} (C : Set α) [Fintype C] (d : ℕ)
    (v : α → Fin d → ZMod 2) : (C → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
  { toFun := fun g => ∑ x : C, g x • v x.1
    map_add' := fun g₁ g₂ => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun r g => by simp [mul_smul, Finset.smul_sum] }

private lemma noU24_odd_circuit_ker2_false {α : Type*} (M : Matroid α)
    (hfin : M.E.Finite) (hno : NoU24 M) (C : Set α) (hC : M.IsCircuit C) (hodd : Odd C.ncard)
    (h : α) (hhE : h ∈ M.E) (hhC : h ∉ C) (hh_nl : M.IsNonloop h)
    (d : ℕ) (v : α → Fin d → ZMod 2)
    (hv : ∀ I ⊆ (M.contract {h}).E, (M.contract {h}).Indep I ↔ LinearIndependent (ZMod 2) (fun e : I => v e.1))
    (hCE' : C ⊆ (M.contract {h}).E) (hCfin : C.Finite) [Fintype C]
    (x₀ : α) (hx₀C : x₀ ∈ C) (hh_clC : h ∈ M.closure C)
    (J : Set α) (hJ : (M.contract {h}).IsBasis J C) (hJsubC : J ⊆ C) (hJcard : J.ncard + 2 = C.ncard)
    (hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (evalVecLin C d v)) = 2)
    (hker_even : ∀ g : C → ZMod 2, g ∈ LinearMap.ker (evalVecLin C d v) →
      Even (Finset.univ.filter (fun x : C => g x ≠ 0)).card) : False := by
  classical
  have : M.Finite := ⟨hfin⟩
  let φ := evalVecLin C d v
  let bK := Module.finBasisOfFinrankEq (ZMod 2) (LinearMap.ker φ) hker_dim
  let g₁ : C → ZMod 2 := (bK 0).1
  let g₂ : C → ZMod 2 := (bK 1).1
  have hg₁ker : g₁ ∈ LinearMap.ker φ := (bK 0).2
  have hg₂ker : g₂ ∈ LinearMap.ker φ := (bK 1).2
  have hker_eq : ∀ g : C → ZMod 2, g ∈ LinearMap.ker φ →
      g = 0 ∨ g = g₁ ∨ g = g₂ ∨ g = g₁ + g₂ := by
    intro g hg
    let c := bK.repr ⟨g, hg⟩
    have hrepr : (⟨g, hg⟩ : LinearMap.ker φ) = c 0 • bK 0 + c 1 • bK 1 := by
      have hsum := bK.sum_repr ⟨g, hg⟩
      rw [Fin.sum_univ_two] at hsum
      exact hsum.symm
    have hg_eq : g = c 0 • g₁ + c 1 • g₂ := congrArg Subtype.val hrepr
    by_cases h0 : c 0 = 0 <;> by_cases h1 : c 1 = 0
    · simp [hg_eq, h0, h1]
    · simp [hg_eq, h0, zmod2_eq_one_of_ne_zero _ h1]
    · simp [hg_eq, zmod2_eq_one_of_ne_zero _ h0, h1]
    · simp [hg_eq, zmod2_eq_one_of_ne_zero _ h0, zmod2_eq_one_of_ne_zero _ h1]
  let S₁ : Finset C := Finset.univ.filter (fun x : C => g₁ x ≠ 0)
  let S₂ : Finset C := Finset.univ.filter (fun x : C => g₂ x ≠ 0)
  let S₃ : Finset C := Finset.univ.filter (fun x : C => (g₁ + g₂) x ≠ 0)
  have hS₁₂_cov : S₁ ∪ S₂ = Finset.univ := by
    ext x
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_contra hnot
    push Not at hnot
    have hker_zero : ∀ g ∈ LinearMap.ker φ, g x = 0 := by
      intro g hg
      rcases hker_eq g hg with rfl | rfl | rfl | rfl
      · rfl
      · exact hnot.1
      · exact hnot.2
      · simp [Pi.add_apply, hnot.1, hnot.2]
    have hx_ind : ∀ J' : Set α, (M.contract {h}).IsBasis J' (C \ {x.1}) →
        (M.contract {h}).Indep (insert x.1 J') := by
      intro J' hJ'
      have hJ'sub : J' ⊆ C \ {x.1} := hJ'.subset
      have hxJ' : x.1 ∉ J' := fun h => (hJ'sub h).2 rfl
      have hliJ' : LinearIndependent (ZMod 2) (fun u : J' => v u.1) :=
        (hv J' (hJ'sub.trans (Set.sdiff_subset.trans hCE'))).mp hJ'.indep
      rw [hv _ (Set.insert_subset (hCE' x.2) (hJ'sub.trans (Set.sdiff_subset.trans hCE')))]
      have : Fintype ↥(insert x.1 J') := (hCfin.subset (Set.insert_subset x.2 (hJ'sub.trans Set.sdiff_subset))).fintype
      rw [Fintype.linearIndependent_iff]
      intro f hf u
      let g : C → ZMod 2 := fun y =>
        if hy : y.1 ∈ insert x.1 J' then f ⟨y.1, hy⟩ else 0
      have hgker : g ∈ LinearMap.ker φ := by
        change ∑ y : C, g y • v y.1 = 0
        rw [← hf, ← Finset.sum_subset (s₁ := Finset.univ.filter (fun y : C => y.1 ∈ insert x.1 J')) (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun y hy => ⟨y.1, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro y1 _ y2 _ h; exact Subtype.ext (congrArg (Subtype.val : ↥(insert x.1 J') → α) h)
          · intro w _
            have hwC : w.1 ∈ C := (Set.insert_subset x.2 (hJ'sub.trans Set.sdiff_subset)) w.2
            exact ⟨⟨w.1, hwC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩
          · intro y hy
            have hy' : y.1 ∈ insert x.1 J' := (Finset.mem_filter.mp hy).2
            dsimp only [g]; rw [dif_pos hy']
        · intro y _ hy
          have hy' : y.1 ∉ insert x.1 J' := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only [g]; rw [dif_neg hy', zero_smul]
      have hgx0 : g x = 0 := hker_zero g hgker
      have hfx0 : f ⟨x.1, Set.mem_insert x.1 J'⟩ = 0 := by simpa [g] using hgx0
      by_cases hux : u.1 = x.1
      · have hu_eq : u = ⟨x.1, Set.mem_insert x.1 J'⟩ := Subtype.ext hux
        rw [hu_eq]; exact hfx0
      · have : Fintype J' := (hCfin.subset (hJ'sub.trans Set.sdiff_subset)).fintype
        have hliJ'' := Fintype.linearIndependent_iff.mp hliJ'
        let f' : J' → ZMod 2 := fun w => f ⟨w.1, Set.mem_insert_of_mem x.1 w.2⟩
        have hf'sum : ∑ w : J', f' w • v w.1 = 0 := by
          rw [← hf, ← Finset.add_sum_erase Finset.univ (fun w : ↥(insert x.1 J') => f w • v w.1) (Finset.mem_univ (⟨x.1, Set.mem_insert x.1 J'⟩ : ↥(insert x.1 J'))),
              hfx0, zero_smul, zero_add]
          refine Finset.sum_bij (fun w _ => ⟨w.1, Set.mem_insert_of_mem x.1 w.2⟩) ?_ ?_ ?_ ?_
          · intro w _; exact Finset.mem_erase.mpr ⟨fun h => hxJ' (congrArg Subtype.val h ▸ w.2), Finset.mem_univ _⟩
          · intro w1 _ w2 _ h; exact Subtype.ext (congrArg (Subtype.val : ↥(insert x.1 J') → α) h)
          · intro w hw
            have hne : w.1 ≠ x.1 := fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h)
            exact ⟨⟨w.1, (Set.mem_insert_iff.mp w.2).resolve_left hne⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        have huJ' : u.1 ∈ J' := (Set.mem_insert_iff.mp u.2).resolve_left hux
        exact hliJ'' f' hf'sum ⟨u.1, huJ'⟩
    obtain ⟨J', hJ'⟩ := (M.contract {h}).exists_isBasis (C \ {x.1}) (Set.sdiff_subset.trans hCE')
    have hJ'ins : (M.contract {h}).Indep (insert x.1 J') := hx_ind J' hJ'
    have hJ'le : (insert x.1 J').ncard ≤ J.ncard := by
      have h1 : (insert x.1 J').encard ≤ J.encard :=
        (hJ'ins.encard_le_eRk_of_subset (Set.insert_subset x.2 (hJ'.subset.trans Set.sdiff_subset))).trans_eq hJ.eRk_eq_encard
      have hfin1 : (insert x.1 J').Finite := hCfin.subset (Set.insert_subset x.2 (hJ'.subset.trans Set.sdiff_subset))
      have hfin2 : J.Finite := hCfin.subset hJsubC
      rw [← hfin1.cast_ncard_eq, ← hfin2.cast_ncard_eq] at h1
      exact Nat.cast_le.mp h1
    have hxJ' : x.1 ∉ J' := fun hm => (hJ'.subset hm).2 rfl
    rw [Set.ncard_insert_of_notMem hxJ' (hCfin.subset (hJ'.subset.trans Set.sdiff_subset))] at hJ'le
    have hJ'M : M.IsBasis (insert h J') (insert h (C \ {x.1})) := by
      have hJ'M_ind := (hh_nl.contractElem_indep_iff.mp hJ'.indep).2
      refine hJ'M_ind.isBasis_of_subset_of_subset_closure (Set.insert_subset_insert hJ'.subset) ?_
      rintro y (rfl | hy)
      · exact M.subset_closure _ hJ'M_ind.subset_ground (Set.mem_insert y J')
      · have hycl' : y ∈ (M.contract {h}).closure J' := hJ'.subset_closure hy
        rw [Matroid.contract_closure_eq] at hycl'
        simpa [Set.union_singleton] using hycl'.1
    have hind_x : M.Indep (C \ {x.1}) := hC.sdiff_singleton_indep x.2
    have hle_M : (C \ {x.1}).encard ≤ (insert h J').encard :=
      (hind_x.encard_le_eRk_of_subset (Set.subset_insert h _)).trans_eq hJ'M.eRk_eq_encard
    have hnc_M : (C \ {x.1}).ncard ≤ (insert h J').ncard := by
      have hf1 : (C \ {x.1}).Finite := hCfin.subset Set.sdiff_subset
      have hf2 : (insert h J').Finite := (hCfin.subset (hJ'.subset.trans Set.sdiff_subset)).insert h
      rw [← hf1.cast_ncard_eq, ← hf2.cast_ncard_eq] at hle_M
      exact Nat.cast_le.mp hle_M
    rw [Set.ncard_sdiff_singleton_of_mem x.2,
        Set.ncard_insert_of_notMem (hh_nl.contractElem_indep_iff.mp hJ'.indep).1
          (hCfin.subset (hJ'.subset.trans Set.sdiff_subset))] at hnc_M
    omega
  let A : Finset C := S₁ ∩ S₂
  let B₁ : Finset C := S₁ \ S₂
  let D₁ : Finset C := S₂ \ S₁
  have hS₁_ev : Even S₁.card := hker_even g₁ hg₁ker
  have hS₂_ev : Even S₂.card := hker_even g₂ hg₂ker
  have hS₃_ev : Even S₃.card := hker_even (g₁ + g₂) (Submodule.add_mem _ hg₁ker hg₂ker)
  have hS₃_eq : S₃ = B₁ ∪ D₁ := by
    ext x
    simp only [S₃, B₁, D₁, S₁, S₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, Pi.add_apply]
    by_cases h1 : g₁ x = 0 <;> by_cases h2 : g₂ x = 0
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · rw [zmod2_eq_one_of_ne_zero _ h1, zmod2_eq_one_of_ne_zero _ h2]; decide
  have hAB_card : A.card + B₁.card = S₁.card := by
    have := Finset.card_inter_add_card_sdiff S₁ S₂
    simpa [A, B₁] using this
  have hAD_card : A.card + D₁.card = S₂.card := by
    have := Finset.card_inter_add_card_sdiff S₂ S₁
    simpa [A, D₁, Finset.inter_comm] using this
  have hBD_card : B₁.card + D₁.card = S₃.card := by
    rw [hS₃_eq, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hABD_card : A.card + B₁.card + D₁.card = C.ncard := by
    have htot : (S₁ ∪ S₂).card = C.ncard := by
      rw [hS₁₂_cov, Finset.card_univ, Set.ncard_eq_toFinset_card C hCfin, Set.Finite.card_toFinset]
    have hunion : S₁ ∪ S₂ = S₁ ∪ D₁ := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, D₁]; tauto
    have hdisj : Disjoint S₁ D₁ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 hx1
    rw [hunion, Finset.card_union_of_disjoint hdisj] at htot
    omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by
    rcases hS₁_ev with ⟨k1, hk1⟩; rcases hS₂_ev with ⟨k2, hk2⟩
    rcases hS₃_ev with ⟨k3, hk3⟩; rcases hodd with ⟨ko, hko⟩; omega)
  have hB₁_ne : B₁.Nonempty := Finset.card_pos.mp (by
    rcases hS₁_ev with ⟨k1, hk1⟩; rcases hS₂_ev with ⟨k2, hk2⟩
    rcases hS₃_ev with ⟨k3, hk3⟩; rcases hodd with ⟨ko, hko⟩; omega)
  have hD₁_ne : D₁.Nonempty := Finset.card_pos.mp (by
    rcases hS₁_ev with ⟨k1, hk1⟩; rcases hS₂_ev with ⟨k2, hk2⟩
    rcases hS₃_ev with ⟨k3, hk3⟩; rcases hodd with ⟨ko, hko⟩; omega)
  obtain ⟨x, hxA⟩ := hA_ne
  obtain ⟨y, hyB₁⟩ := hB₁_ne
  obtain ⟨z, hzD₁⟩ := hD₁_ne
  have hx1 : g₁ x ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hxA).1).2
  have hx2 : g₂ x ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hxA).2).2
  have hy1 : g₁ y ≠ 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyB₁).1).2
  have hy2 : g₂ y = 0 := by
    by_contra hne
    exact (Finset.mem_sdiff.mp hyB₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have hz1 : g₁ z = 0 := by
    by_contra hne
    exact (Finset.mem_sdiff.mp hzD₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have hz2 : g₂ z ≠ 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzD₁).1).2
  have hxy : x.1 ≠ y.1 := fun h => by have : x = y := Subtype.ext h; subst this; exact hx2 hy2
  have hxz : x.1 ≠ z.1 := fun h => by have : x = z := Subtype.ext h; subst this; exact hx1 hz1
  have hyz : y.1 ≠ z.1 := fun h => by have : y = z := Subtype.ext h; subst this; exact hy1 hz1
  let I : Set α := C \ {x.1, y.1, z.1}
  have hI_ind : M.Indep I := (hC.sdiff_singleton_indep x.2).subset (fun w hw => ⟨hw.1, fun h => hw.2 (Or.inl h)⟩)
  have hind_pair_C : ∀ u w : C, u ≠ w → u.1 ∈ ({x.1, y.1, z.1} : Set α) → w.1 ∈ ({x.1, y.1, z.1} : Set α) →
      M.Indep (I ∪ {u.1, w.1}) := by
    intro u w huw hu hw
    have hu' : u = x ∨ u = y ∨ u = z := by
      rcases hu with h1 | h1 | h1
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Or.inl (Subtype.ext h1))
      · exact Or.inr (Or.inr (Subtype.ext h1))
    have hw' : w = x ∨ w = y ∨ w = z := by
      rcases hw with h2 | h2 | h2
      · exact Or.inl (Subtype.ext h2)
      · exact Or.inr (Or.inl (Subtype.ext h2))
      · exact Or.inr (Or.inr (Subtype.ext h2))
    obtain ⟨t, htC, htu, htw⟩ : ∃ t ∈ ({x, y, z} : Set C), t ≠ u ∧ t ≠ w := by
      rcases hu' with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl
      · exact absurd rfl huw
      · exact ⟨z, by simp, fun h => hxz (congrArg Subtype.val h).symm, fun h => hyz (congrArg Subtype.val h).symm⟩
      · exact ⟨y, by simp, fun h => hxy (congrArg Subtype.val h).symm, fun h => hyz (congrArg Subtype.val h)⟩
      · exact ⟨z, by simp, fun h => hyz (congrArg Subtype.val h).symm, fun h => hxz (congrArg Subtype.val h).symm⟩
      · exact absurd rfl huw
      · exact ⟨x, by simp, fun h => hxy (congrArg Subtype.val h), fun h => hxz (congrArg Subtype.val h)⟩
      · exact ⟨y, by simp, fun h => hyz (congrArg Subtype.val h), fun h => hxy (congrArg Subtype.val h).symm⟩
      · exact ⟨x, by simp, fun h => hxz (congrArg Subtype.val h), fun h => hxy (congrArg Subtype.val h)⟩
      · exact absurd rfl huw
    refine (hC.sdiff_singleton_indep t.2).subset ?_
    rintro a (haI | rfl | rfl)
    · refine ⟨haI.1, fun hat => haI.2 ?_⟩
      subst hat
      rcases htC with rfl | rfl | rfl <;> simp
    · exact ⟨u.2, fun h => htu (Subtype.ext h.symm)⟩
    · exact ⟨w.2, fun h => htw (Subtype.ext h.symm)⟩
  have hind_h : ∀ u : C, u = x ∨ u = y ∨ u = z → M.Indep (I ∪ {h, u.1}) := by
    intro u hu
    have heq : I ∪ {h, u.1} = insert h (I ∪ {u.1}) := by ext w; simp
    rw [heq]
    have hsubC : I ∪ {u.1} ⊆ C := Set.union_subset Set.sdiff_subset (Set.singleton_subset_iff.mpr u.2)
    suffices h' : (M.contract {h}).Indep (I ∪ {u.1}) from (hh_nl.contractElem_indep_iff.mp h').2
    rw [hv _ (hsubC.trans hCE')]
    have : Fintype ↥(I ∪ {u.1}) := (hCfin.subset hsubC).fintype
    rw [Fintype.linearIndependent_iff]
    intro f hf w
    let g : C → ZMod 2 := fun t => if ht : t.1 ∈ I ∪ {u.1} then f ⟨t.1, ht⟩ else 0
    have hgker : g ∈ LinearMap.ker φ := by
      change ∑ t : C, g t • v t.1 = 0
      rw [← hf, ← Finset.sum_subset (s₁ := Finset.univ.filter (fun t : C => t.1 ∈ I ∪ {u.1})) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t1 _ t2 _ h; exact Subtype.ext (congrArg (Subtype.val : ↥(I ∪ {u.1}) → α) h)
        · intro t _; exact ⟨⟨t.1, hsubC t.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
        · intro t ht; dsimp only [g]; rw [dif_pos (Finset.mem_filter.mp ht).2]
      · intro t _ ht
        have : t.1 ∉ I ∪ {u.1} := fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        dsimp only [g]; rw [dif_neg this, zero_smul]
    have hg0 : g = 0 := by
      rcases hker_eq g hgker with h0 | h1 | h2 | h3
      · exact h0
      · exfalso
        rcases hu with rfl | rfl | rfl
        · have : g y = 0 := by simp [g, I, hxy.symm, hyz]
          rw [h1] at this; exact hy1 this
        · have : g x = 0 := by simp [g, I, hxy, hxz]
          rw [h1] at this; exact hx1 this
        · have : g x = 0 := by simp [g, I, hxy, hxz]
          rw [h1] at this; exact hx1 this
      · exfalso
        rcases hu with rfl | rfl | rfl
        · have : g z = 0 := by simp [g, I, hxz.symm, hyz.symm]
          rw [h2] at this; exact hz2 this
        · have : g x = 0 := by simp [g, I, hxy, hxz]
          rw [h2] at this; exact hx2 this
        · have : g x = 0 := by simp [g, I, hxy, hxz]
          rw [h2] at this; exact hx2 this
      · exfalso
        have hy3 : (g₁ + g₂) y ≠ 0 := by simp [Pi.add_apply, hy2, hy1]
        have hz3 : (g₁ + g₂) z ≠ 0 := by simp [Pi.add_apply, hz1, hz2]
        rcases hu with rfl | rfl | rfl
        · have : g y = 0 := by simp [g, I, hxy.symm, hyz]
          rw [h3] at this; exact hy3 this
        · have : g z = 0 := by simp [g, I, hxz.symm, hyz.symm]
          rw [h3] at this; exact hz3 this
        · have : g y = 0 := by simp [g, I, hxy.symm, hyz]
          rw [h3] at this; exact hy3 this
    have := congrFun hg0 ⟨w.1, hsubC w.2⟩
    dsimp only [g, Pi.zero_apply] at this
    rwa [dif_pos w.2] at this
  have hdep_h_pair : ∀ u w : C, u.1 ∈ ({x.1, y.1, z.1} : Set α) → w.1 ∈ ({x.1, y.1, z.1} : Set α) →
      u ≠ w → ¬ M.Indep (I ∪ {h, u.1, w.1}) := by
    intro u w hu hw huw hind
    have hsub : I ∪ {h, u.1, w.1} ⊆ insert h C := by
      rintro a (haI | rfl | rfl | rfl)
      · exact Or.inr haI.1
      · exact Or.inl rfl
      · exact Or.inr u.2
      · exact Or.inr w.2
    have hbasis_x₀ : M.IsBasis (C \ {x₀}) (insert h C) := by
      refine (hC.sdiff_singleton_indep hx₀C).isBasis_of_subset_of_subset_closure
        (Set.sdiff_subset.trans (Set.subset_insert h C)) ?_
      have hclC : C ⊆ M.closure (C \ {x₀}) := by
        intro a ha
        by_cases hax : a = x₀
        · subst hax
          have hnot := (hC.sdiff_singleton_indep hx₀C).insert_indep_iff.not.mp (by
            rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx₀C]; exact hC.dep.not_indep)
          by_contra hnc; exact hnot (Or.inl ⟨hC.subset_ground hx₀C, hnc⟩)
        · exact M.subset_closure _ (Set.sdiff_subset.trans hC.subset_ground) ⟨ha, hax⟩
      rintro a (rfl | haC)
      · exact M.closure_subset_closure_of_subset_closure hclC hh_clC
      · exact hclC haC
    have hle : (I ∪ {h, u.1, w.1}).encard ≤ (C \ {x₀}).encard := (hind.encard_le_eRk_of_subset hsub).trans_eq hbasis_x₀.eRk_eq_encard
    have hf1 : (I ∪ {h, u.1, w.1}).Finite := (hCfin.insert h).subset hsub
    have hf2 : (C \ {x₀}).Finite := hCfin.subset Set.sdiff_subset
    rw [← hf1.cast_ncard_eq, ← hf2.cast_ncard_eq] at hle
    have hnc := Nat.cast_le.mp hle
    have hcard_I : I.ncard + 3 = C.ncard := by
      have h3sub : ({x.1, y.1, z.1} : Set α) ⊆ C := by
        rintro a (rfl | rfl | rfl); exact x.2; exact y.2; exact z.2
      have h3 : ({x.1, y.1, z.1} : Set α).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]) (Set.toFinite _),
            Set.ncard_pair hyz]
      have hd := Set.ncard_sdiff_add_ncard_of_subset h3sub hCfin
      change I.ncard + ({x.1, y.1, z.1} : Set α).ncard = C.ncard at hd
      omega
    have hdisj : Disjoint I {h, u.1, w.1} := by
      rw [Set.disjoint_left]
      rintro a haI (rfl | rfl | rfl)
      · exact hhC haI.1
      · exact haI.2 hu
      · exact haI.2 hw
    have h3' : ({h, u.1, w.1} : Set α).ncard = 3 := by
      have hhu : h ≠ u.1 := fun e => hhC (e ▸ u.2)
      have hhw : h ≠ w.1 := fun e => hhC (e ▸ w.2)
      rw [Set.ncard_insert_of_notMem (by simp [hhu, hhw]) (Set.toFinite _),
          Set.ncard_pair (fun e => huw (Subtype.ext e))]
    rw [Set.ncard_union_eq hdisj (hCfin.subset Set.sdiff_subset) (Set.toFinite _), h3',
        Set.ncard_sdiff_singleton_of_mem hx₀C] at hnc
    omega
  have hdep_xyz : ¬ M.Indep (I ∪ {x.1, y.1, z.1}) := by
    have heq : I ∪ {x.1, y.1, z.1} = C := by
      ext w
      simp only [I, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hwC, _⟩ | rfl | rfl | rfl); exact hwC; exact x.2; exact y.2; exact z.2
      · intro hwC
        by_cases h1 : w = x.1
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : w = y.1
          · exact Or.inr (Or.inr (Or.inl h2))
          · by_cases h3 : w = z.1
            · exact Or.inr (Or.inr (Or.inr h3))
            · exact Or.inl ⟨hwC, by rintro (rfl | rfl | rfl); exact h1 rfl; exact h2 rfl; exact h3 rfl⟩
    rw [heq]; exact hC.dep.not_indep
  exact hno I h x.1 y.1 z.1 hI_ind hhE (hC.subset_ground x.2) (hC.subset_ground y.2) (hC.subset_ground z.2)
    (fun hm => hhC hm.1) (fun hm => hm.2 (Or.inl rfl))
    (fun hm => hm.2 (Or.inr (Or.inl rfl))) (fun hm => hm.2 (Or.inr (Or.inr rfl)))
    (fun e => hhC (e ▸ x.2)) (fun e => hhC (e ▸ y.2)) (fun e => hhC (e ▸ z.2))
    hxy hxz hyz
    (hind_h x (Or.inl rfl)) (hind_h y (Or.inr (Or.inl rfl))) (hind_h z (Or.inr (Or.inr rfl)))
    (hind_pair_C x y (fun e => hxy (congrArg Subtype.val e)) (by simp) (by simp))
    (hind_pair_C x z (fun e => hxz (congrArg Subtype.val e)) (by simp) (by simp))
    (hind_pair_C y z (fun e => hyz (congrArg Subtype.val e)) (by simp) (by simp))
    ⟨hdep_h_pair x y (by simp) (by simp) (fun e => hxy (congrArg Subtype.val e)),
     hdep_h_pair x z (by simp) (by simp) (fun e => hxz (congrArg Subtype.val e)),
     hdep_h_pair y z (by simp) (by simp) (fun e => hyz (congrArg Subtype.val e)),
     hdep_xyz⟩

private lemma noU24_odd_circuit_contract_false {α : Type*} (M : Matroid α)
    (hfin : M.E.Finite) (hno : NoU24 M) (C : Set α) (hC : M.IsCircuit C) (hodd : Odd C.ncard)
    (h : α) (hhE : h ∈ M.E) (hhC : h ∉ C) (hh_nl : M.IsNonloop h)
    (hM'fin : (M.contract {h}).E.Finite) (hK' : (M.contract {h}).IsCocircuit C)
    (hC' : ¬ (M.contract {h}).IsCircuit C)
    (hM'even : ∀ C₁ K₁ : Set α, (M.contract {h}).IsCircuit C₁ → (M.contract {h}).IsCocircuit K₁ →
      Even (C₁ ∩ K₁).ncard) : False := by
  classical
  have : M.Finite := ⟨hfin⟩
  obtain ⟨d, v, hv⟩ := evenInter_isBinary (M.contract {h}) hM'fin hM'even
  have hCE' : C ⊆ (M.contract {h}).E := fun x hx => ⟨hC.subset_ground hx, fun heq => hhC (heq ▸ hx)⟩
  have hCfin : C.Finite := hfin.subset hC.subset_ground
  have : Fintype C := hCfin.fintype
  have hCdep' : ¬ (M.contract {h}).Indep C := by
    intro hind
    rw [hh_nl.contractElem_indep_iff] at hind
    exact hC.dep.not_indep (hind.2.subset (Set.subset_insert h C))
  have hnot_all_ind : ∃ x₀ ∈ C, ¬ (M.contract {h}).Indep (C \ {x₀}) := by
    by_contra hall
    push Not at hall
    apply hC'
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    exact ⟨⟨hCdep', hCE'⟩, hall⟩
  obtain ⟨x₀, hx₀C, hdep_x₀⟩ := hnot_all_ind
  have hh_clC : h ∈ M.closure C := by
    have hind_x₀ : M.Indep (C \ {x₀}) := hC.sdiff_singleton_indep hx₀C
    have hdep_ins : ¬ M.Indep (insert h (C \ {x₀})) := by
      intro hind
      apply hdep_x₀
      rw [hh_nl.contractElem_indep_iff]
      exact ⟨fun hm => hhC hm.1, hind⟩
    have hnot := hind_x₀.insert_indep_iff.not.mp hdep_ins
    have hcl : h ∈ M.closure (C \ {x₀}) := by
      by_contra hnc
      exact hnot (Or.inl ⟨hhE, hnc⟩)
    exact M.closure_subset_closure Set.sdiff_subset hcl
  obtain ⟨J, hJ⟩ := (M.contract {h}).exists_isBasis C
  have hJsubC : J ⊆ C := hJ.subset
  have hJind' : (M.contract {h}).Indep J := hJ.indep
  have hJindM : h ∉ J ∧ M.Indep (insert h J) := hh_nl.contractElem_indep_iff.mp hJind'
  have hJcard : J.ncard + 2 = C.ncard := by
    have hbasis_x₀ : M.IsBasis (C \ {x₀}) (insert h C) := by
      refine (hC.sdiff_singleton_indep hx₀C).isBasis_of_subset_of_subset_closure
        (Set.sdiff_subset.trans (Set.subset_insert h C)) ?_
      have hclC : C ⊆ M.closure (C \ {x₀}) := by
        intro y hy
        by_cases hyx : y = x₀
        · subst hyx
          have hnot := (hC.sdiff_singleton_indep hx₀C).insert_indep_iff.not.mp (by
            rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx₀C]; exact hC.dep.not_indep)
          by_contra hnc
          exact hnot (Or.inl ⟨hC.subset_ground hx₀C, hnc⟩)
        · exact M.subset_closure _ (Set.sdiff_subset.trans hC.subset_ground) ⟨hy, hyx⟩
      rintro y (rfl | hyC)
      · exact M.closure_subset_closure_of_subset_closure hclC hh_clC
      · exact hclC hyC
    have hbasis_hJ : M.IsBasis (insert h J) (insert h C) := by
      refine hJindM.2.isBasis_of_subset_of_subset_closure (Set.insert_subset_insert hJsubC) ?_
      rintro y (hyh | hyC)
      · subst hyh; exact M.subset_closure _ hJindM.2.subset_ground (Set.mem_insert y J)
      · have hycl' : y ∈ (M.contract {h}).closure J := hJ.subset_closure hyC
        rw [Matroid.contract_closure_eq] at hycl'
        simpa [Set.union_singleton] using hycl'.1
    have heq_card : (insert h J).encard = (C \ {x₀}).encard := hbasis_hJ.encard_eq_eRk.trans hbasis_x₀.encard_eq_eRk.symm
    have hnc : (insert h J).ncard = (C \ {x₀}).ncard :=
      (Set.ncard_def _).symm ▸ (Set.ncard_def _).symm ▸ congrArg ENat.toNat heq_card
    rw [Set.ncard_insert_of_notMem hJindM.1 (hCfin.subset hJsubC),
        Set.ncard_sdiff_singleton_of_mem hx₀C] at hnc
    omega
  let φ := evalVecLin C d v
  have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range φ) = J.ncard := by
    have hJfin : J.Finite := hCfin.subset hJsubC
    have : Fintype J := hJfin.fintype
    have hliJ : LinearIndependent (ZMod 2) (fun u : J => v u.1) :=
      (hv J (hJsubC.trans hCE')).mp hJind'
    have hspan_eq : LinearMap.range φ = Submodule.span (ZMod 2) (Set.range fun u : J => v u.1) := by
      apply le_antisymm
      · rintro _ ⟨g, rfl⟩
        apply Submodule.sum_mem
        intro x _
        apply Submodule.smul_mem
        by_cases hxJ : x.1 ∈ J
        · exact Submodule.subset_span ⟨⟨x.1, hxJ⟩, rfl⟩
        · have hdepJx : ¬ (M.contract {h}).Indep (insert x.1 J) := by
            intro hind
            have heqJ := hJ.1.eq_of_subset ⟨hind, Set.insert_subset x.2 hJsubC⟩ (Set.subset_insert x.1 J)
            exact hxJ (heqJ.symm ▸ Set.mem_insert x.1 J)
          have hnotli : ¬ LinearIndependent (ZMod 2) (fun u : ↥(insert x.1 J) => v u.1) :=
            fun hli => hdepJx ((hv _ (Set.insert_subset (hCE' x.2) (hJsubC.trans hCE'))).mpr hli)
          have : Fintype ↥(insert x.1 J) := (hCfin.subset (Set.insert_subset x.2 hJsubC)).fintype
          rw [Fintype.linearIndependent_iff] at hnotli
          push Not at hnotli
          obtain ⟨f, hfsum, u₀, hfu₀⟩ := hnotli
          have hfx : f ⟨x.1, Set.mem_insert x.1 J⟩ ≠ 0 := by
            intro hfx0
            have hliJ' := Fintype.linearIndependent_iff.mp hliJ
            let f' : J → ZMod 2 := fun u => f ⟨u.1, Set.mem_insert_of_mem x.1 u.2⟩
            have hf'sum : ∑ u : J, f' u • v u.1 = 0 := by
              rw [← hfsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨x.1, Set.mem_insert x.1 J⟩ : ↥(insert x.1 J)))]
              simp only [hfx0, zero_smul, zero_add]
              refine Finset.sum_bij (fun u _ => ⟨u.1, Set.mem_insert_of_mem x.1 u.2⟩) ?_ ?_ ?_ ?_
              · intro u _; exact Finset.mem_erase.mpr ⟨fun h => hxJ (congrArg Subtype.val h ▸ u.2), Finset.mem_univ _⟩
              · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (Subtype.val : ↥(insert x.1 J) → α) h)
              · intro w hw
                have hne : w.1 ≠ x.1 := fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h)
                exact ⟨⟨w.1, (Set.mem_insert_iff.mp w.2).resolve_left hne⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            have hu₀ne : u₀.1 ≠ x.1 := fun h => hfu₀ (by have : u₀ = ⟨x.1, Set.mem_insert x.1 J⟩ := Subtype.ext h; rw [this]; exact hfx0)
            have hu₀J : u₀.1 ∈ J := (Set.mem_insert_iff.mp u₀.2).resolve_left hu₀ne
            exact hfu₀ (hliJ' f' hf'sum ⟨u₀.1, hu₀J⟩)
          have hfx1 : f ⟨x.1, Set.mem_insert x.1 J⟩ = 1 := zmod2_eq_one_of_ne_zero _ hfx
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨x.1, Set.mem_insert x.1 J⟩),
              hfx1, one_smul] at hfsum
          have hvx : v x.1 = ∑ u ∈ Finset.univ.erase ⟨x.1, Set.mem_insert x.1 J⟩, f u • v u.1 := by
            have h2s : ∀ a : Fin d → ZMod 2, a + a = 0 := fun a => by
              rw [← two_smul (ZMod 2), (by decide : (2 : ZMod 2) = 0), zero_smul]
            calc v x.1 = v x.1 + 0 := (add_zero _).symm
              _ = v x.1 + ((∑ u ∈ Finset.univ.erase ⟨x.1, Set.mem_insert x.1 J⟩, f u • v u.1) +
                  (∑ u ∈ Finset.univ.erase ⟨x.1, Set.mem_insert x.1 J⟩, f u • v u.1)) := by rw [h2s]
              _ = (v x.1 + ∑ u ∈ Finset.univ.erase ⟨x.1, Set.mem_insert x.1 J⟩, f u • v u.1) +
                  ∑ u ∈ Finset.univ.erase ⟨x.1, Set.mem_insert x.1 J⟩, f u • v u.1 := (add_assoc _ _ _).symm
              _ = ∑ u ∈ Finset.univ.erase ⟨x.1, Set.mem_insert x.1 J⟩, f u • v u.1 := by rw [hfsum, zero_add]
          rw [hvx]
          apply Submodule.sum_mem
          intro u hu
          apply Submodule.smul_mem
          have hne : u.1 ≠ x.1 := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
          exact Submodule.subset_span ⟨⟨u.1, (Set.mem_insert_iff.mp u.2).resolve_left hne⟩, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨u, rfl⟩
        refine ⟨Pi.single ⟨u.1, hJsubC u.2⟩ (1 : ZMod 2), ?_⟩
        simp [φ, evalVecLin]
    rw [hspan_eq, finrank_span_eq_card hliJ, Set.ncard_eq_toFinset_card J hJfin, Set.Finite.card_toFinset]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hCcard : Fintype.card C = C.ncard := by
      rw [Set.ncard_eq_toFinset_card C hCfin, Set.Finite.card_toFinset]
    rw [Module.finrank_pi, hrange_dim, hCcard] at hrn
    omega
  have hker_even : ∀ g : C → ZMod 2, g ∈ LinearMap.ker φ →
      Even (Finset.univ.filter (fun x : C => g x ≠ 0)).card := by
    intro g
    induction hsz : (Finset.univ.filter (fun x : C => g x ≠ 0)).card using Nat.strong_induction_on generalizing g with
    | h m ihm =>
      intro hg
      by_cases hm0 : m = 0
      · rw [hm0]; exact Even.zero
      · let S : Set α := (fun x : C => x.1) '' {x : C | g x ≠ 0}
        have hSC : S ⊆ C := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hSdep : ¬ (M.contract {h}).Indep S := by
          intro hind
          have hliS := (hv S (hSC.trans hCE')).mp hind
          have : Fintype S := (hCfin.subset hSC).fintype
          have hliS' := Fintype.linearIndependent_iff.mp hliS
          have hsumS : ∑ u : S, (1 : ZMod 2) • v u.1 = 0 := by
            have hg0 : ∑ x : C, g x • v x.1 = 0 := hg
            rw [← hg0, ← Finset.sum_subset (s₁ := Finset.univ.filter (fun x : C => g x ≠ 0)) (Finset.subset_univ _)]
            · refine Finset.sum_bij (fun u _ => ⟨u.1, hSC u.2⟩) ?_ ?_ ?_ ?_
              · intro u _
                rcases u.2 with ⟨x, hx, hxu⟩
                have : (⟨u.1, hSC u.2⟩ : C) = x := Subtype.ext hxu.symm
                rw [this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
              · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (Subtype.val : C → α) h)
              · intro x hx
                exact ⟨⟨x.1, ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩⟩, Finset.mem_univ _, rfl⟩
              · intro u _
                rcases u.2 with ⟨x, hx, hxu⟩
                have hx1 : g ⟨u.1, hSC u.2⟩ = 1 := by
                  have : (⟨u.1, hSC u.2⟩ : C) = x := Subtype.ext hxu.symm
                  rw [this]; exact zmod2_eq_one_of_ne_zero _ hx
                simp [hx1]
            · intro x _ hx
              have hgx : g x = 0 := by
                by_contra hne
                exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              simp [hgx]
          have hSne : (Finset.univ.filter (fun x : C => g x ≠ 0)).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨x, hx⟩ := hSne
          have h1 := hliS' (fun _ => 1) hsumS ⟨x.1, ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩⟩
          exact one_ne_zero h1
        have : (M.contract {h}).Finite := ⟨hM'fin⟩
        obtain ⟨C₁, hC₁S, hC₁⟩ := Matroid.Dep.exists_isCircuit_subset (M := M.contract {h}) ⟨hSdep, hSC.trans hCE'⟩
        have hC₁C : C₁ ⊆ C := hC₁S.trans hSC
        have hC₁even : Even C₁.ncard := by
          have hev := hM'even C₁ C hC₁ hK'
          rwa [Set.inter_eq_left.mpr hC₁C] at hev
        let g₁ : C → ZMod 2 := fun x => if x.1 ∈ C₁ then 1 else 0
        have hg₁ker : g₁ ∈ LinearMap.ker φ := by
          have hC₁dep : ¬ LinearIndependent (ZMod 2) (fun u : C₁ => v u.1) :=
            fun hli => hC₁.dep.not_indep ((hv C₁ (hC₁C.trans hCE')).mpr hli)
          have : Fintype C₁ := (hCfin.subset hC₁C).fintype
          rw [Fintype.linearIndependent_iff] at hC₁dep
          push Not at hC₁dep
          obtain ⟨f, hfsum, u₀, hfu₀⟩ := hC₁dep
          have hfall : ∀ u : C₁, f u = 1 := by
            intro u
            by_contra hne
            have hfu0 : f u = 0 := by
              by_contra h0
              exact hne (zmod2_eq_one_of_ne_zero _ h0)
            have hind' : (M.contract {h}).Indep (C₁ \ {u.1}) := hC₁.sdiff_singleton_indep u.2
            have hli' := Fintype.linearIndependent_iff.mp ((hv _ (Set.sdiff_subset.trans (hC₁C.trans hCE'))).mp hind')
            let f' : ↥(C₁ \ {u.1}) → ZMod 2 := fun w => f ⟨w.1, w.2.1⟩
            have hf'sum : ∑ w : ↥(C₁ \ {u.1}), f' w • v w.1 = 0 := by
              rw [← hfsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hfu0, zero_smul, zero_add]
              refine Finset.sum_bij (fun w _ => ⟨w.1, w.2.1⟩) ?_ ?_ ?_ ?_
              · intro w _; exact Finset.mem_erase.mpr ⟨fun h => w.2.2 (congrArg Subtype.val h), Finset.mem_univ _⟩
              · intro w1 _ w2 _ h; exact Subtype.ext (congrArg (Subtype.val : C₁ → α) h)
              · intro w hw
                have hne' : w.1 ≠ u.1 := fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h)
                exact ⟨⟨w.1, w.2, hne'⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            have hu₀ne : u₀.1 ≠ u.1 := fun h => hfu₀ (by rw [Subtype.ext h]; exact hfu0)
            exact hfu₀ (hli' f' hf'sum ⟨u₀.1, u₀.2, hu₀ne⟩)
          change ∑ x : C, g₁ x • v x.1 = 0
          rw [← hfsum]
          rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun x : C => x.1 ∈ C₁)) (Finset.subset_univ _)]
          · refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro x1 _ x2 _ h; exact Subtype.ext (congrArg (Subtype.val : C₁ → α) h)
            · intro u _; exact ⟨⟨u.1, hC₁C u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩
            · intro x hx
              have hxC₁ : x.1 ∈ C₁ := (Finset.mem_filter.mp hx).2
              simp [g₁, hxC₁, hfall ⟨x.1, hxC₁⟩]
          · intro x _ hx
            have : x.1 ∉ C₁ := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [g₁, this]
        have hsub_supp : Finset.univ.filter (fun x : C => (g + g₁) x ≠ 0) =
            (Finset.univ.filter (fun x : C => g x ≠ 0)) \ (Finset.univ.filter (fun x : C => x.1 ∈ C₁)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Pi.add_apply, g₁]
          by_cases hxC₁ : x.1 ∈ C₁
          · have hgx : g x ≠ 0 := by
              rcases hC₁S hxC₁ with ⟨y, hy, hyx⟩
              have : x = y := Subtype.ext hyx.symm
              rwa [this]
            have hgx1 : g x = 1 := zmod2_eq_one_of_ne_zero _ hgx
            simp [hxC₁, hgx1]; decide
          · simp [hxC₁]
        have hC₁_sub_f : Finset.univ.filter (fun x : C => x.1 ∈ C₁) ⊆
            Finset.univ.filter (fun x : C => g x ≠ 0) := by
          intro x hx
          rcases hC₁S (Finset.mem_filter.mp hx).2 with ⟨y, hy, hyx⟩
          have : x = y := Subtype.ext hyx.symm
          rw [this]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        have hC₁_fcard : (Finset.univ.filter (fun x : C => x.1 ∈ C₁)).card = C₁.ncard := by
          rw [Set.ncard_eq_toFinset_card C₁ (hCfin.subset hC₁C)]
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx; exact (hCfin.subset hC₁C).mem_toFinset.mpr (Finset.mem_filter.mp hx).2
          · intro x1 _ x2 _ h; exact Subtype.ext h
          · intro y hy
            have hyC₁ := (hCfin.subset hC₁C).mem_toFinset.mp hy
            exact ⟨⟨y, hC₁C hyC₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC₁⟩, rfl⟩
        have hlt : (Finset.univ.filter (fun x : C => (g + g₁) x ≠ 0)).card < m := by
          rw [hsub_supp, Finset.card_sdiff_of_subset hC₁_sub_f, hC₁_fcard, hsz]
          have hpos : 0 < C₁.ncard := (Set.ncard_pos (hCfin.subset hC₁C)).mpr hC₁.nonempty
          have hle : C₁.ncard ≤ m := by
            rw [← hC₁_fcard, ← hsz]; exact Finset.card_le_card hC₁_sub_f
          omega
        have hev_rem := ihm _ hlt (g + g₁) rfl (Submodule.add_mem _ hg hg₁ker)
        rw [hsub_supp, Finset.card_sdiff_of_subset hC₁_sub_f, hC₁_fcard] at hev_rem
        have hadd_eq : (Finset.univ.filter (fun x : C => g x ≠ 0)).card =
            ((Finset.univ.filter (fun x : C => g x ≠ 0)).card - C₁.ncard) + C₁.ncard := by
          have hle : C₁.ncard ≤ (Finset.univ.filter (fun x : C => g x ≠ 0)).card := by
            rw [← hC₁_fcard]; exact Finset.card_le_card hC₁_sub_f
          omega
        rw [← hsz, hadd_eq]
        exact hev_rem.add hC₁even
  exact noU24_odd_circuit_ker2_false M hfin hno C hC hodd h hhE hhC hh_nl d v hv hCE' hCfin x₀ hx₀C hh_clC J hJ hJsubC hJcard hker_dim hker_even

private lemma noU24_evenInter_aux :
    ∀ n : ℕ, ∀ {α : Type*} (M : Matroid α), M.E.Finite → M.E.ncard = n → NoU24 M →
      ∀ C K : Set α, M.IsCircuit C → M.IsCocircuit K → Even (C ∩ K).ncard := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α M hfin hcard hno C K hC hK
    classical
    have : M.Finite := ⟨hfin⟩
    by_contra hnot_even
    have hodd : Odd (C ∩ K).ncard := Nat.not_even_iff_odd.mp hnot_even
    have hCKfin : (C ∩ K).Finite := (hfin.subset hC.subset_ground).subset Set.inter_subset_left
    have hCK_ne0 : (C ∩ K).ncard ≠ 0 := by
      intro h0; rw [h0] at hnot_even; exact hnot_even Even.zero
    have hCK_ne1 : (C ∩ K).ncard ≠ 1 := by
      intro h1
      obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h1
      exact hC.inter_isCocircuit_ne_singleton hK he
    have hCK_ge3 : 3 ≤ (C ∩ K).ncard := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hCnt : C.Nontrivial := by
      have hle : (C ∩ K).ncard ≤ C.ncard := Set.ncard_le_ncard Set.inter_subset_left (hfin.subset hC.subset_ground)
      obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (hfin.subset hC.subset_ground)).mp (by omega)
      exact ⟨a, ha, b, hb, hab⟩
    have hKnt : K.Nontrivial := by
      have hle : (C ∩ K).ncard ≤ K.ncard := Set.ncard_le_ncard Set.inter_subset_right (hfin.subset hK.subset_ground)
      obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (hfin.subset hK.subset_ground)).mp (by omega)
      exact ⟨a, ha, b, hb, hab⟩
    by_cases hCK1 : (C \ K).Nonempty
    · obtain ⟨e, heC, heK⟩ := hCK1
      have heE : e ∈ M.E := hC.subset_ground heC
      have hM'fin : (M.contract {e}).E.Finite := hfin.subset Set.sdiff_subset
      have hM'card : (M.contract {e}).E.ncard < n := by
        rw [Matroid.contract_ground, Set.ncard_sdiff_singleton_of_mem heE]
        have hpos : 0 < M.E.ncard := (Set.ncard_pos hfin).mpr ⟨e, heE⟩
        omega
      have hC' : (M.contract {e}).IsCircuit (C \ {e}) := hC.contractElem_isCircuit hCnt heC
      have hK' : (M.contract {e}).IsCocircuit K := by
        rw [Matroid.isCocircuit_def, Matroid.dual_contract, Matroid.delete_isCircuit_iff]
        exact ⟨hK.isCircuit, Set.disjoint_singleton_right.mpr heK⟩
      have hev := ih (M.contract {e}).E.ncard hM'card (M.contract {e}) hM'fin rfl (noU24_contractElem hno e)
        (C \ {e}) K hC' hK'
      have hinter : (C \ {e}) ∩ K = C ∩ K := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨⟨hxC, _⟩, hxK⟩ => ⟨hxC, hxK⟩,
               fun ⟨hxC, hxK⟩ => ⟨⟨hxC, fun h => heK (h ▸ hxK)⟩, hxK⟩⟩
      rw [hinter] at hev
      exact hnot_even hev
    · by_cases hCK2 : (K \ C).Nonempty
      · obtain ⟨e, heK, heC⟩ := hCK2
        have heE : e ∈ M.E := hK.subset_ground heK
        have hM'fin : (M.delete {e}).E.Finite := hfin.subset Set.sdiff_subset
        have hM'card : (M.delete {e}).E.ncard < n := by
          rw [Matroid.delete_ground, Set.ncard_sdiff_singleton_of_mem heE]
          have hpos : 0 < M.E.ncard := (Set.ncard_pos hfin).mpr ⟨e, heE⟩
          omega
        have hC' : (M.delete {e}).IsCircuit C := by
          rw [Matroid.delete_isCircuit_iff]
          exact ⟨hC, Set.disjoint_singleton_right.mpr heC⟩
        have hK' : (M.delete {e}).IsCocircuit (K \ {e}) := by
          rw [Matroid.isCocircuit_def, Matroid.dual_delete]
          exact hK.isCircuit.contractElem_isCircuit hKnt heK
        have hev := ih (M.delete {e}).E.ncard hM'card (M.delete {e}) hM'fin rfl (noU24_delete hno {e})
          C (K \ {e}) hC' hK'
        have hinter : C ∩ (K \ {e}) = C ∩ K := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hxC, hxK, _⟩ => ⟨hxC, hxK⟩,
                 fun ⟨hxC, hxK⟩ => ⟨hxC, hxK, fun h => heC (h ▸ hxC)⟩⟩
        rw [hinter] at hev
        exact hnot_even hev
      · have hCK_eq : C = K := by
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hCK1 hCK2
          exact Set.Subset.antisymm hCK1 hCK2
        subst hCK_eq
        rw [Set.inter_self] at hnot_even hodd hCK_ge3
        let H : Set α := M.E \ C
        have hHE : H ⊆ M.E := Set.sdiff_subset
        have hHfin : H.Finite := hfin.subset hHE
        by_cases hHind : M.Indep H
        · by_cases hHemp : H = ∅
          · have hCE : C = M.E := by
              apply Set.Subset.antisymm hC.subset_ground
              intro x hx
              by_contra hxC
              have : x ∈ H := ⟨hx, hxC⟩
              rw [hHemp] at this
              exact this
            obtain ⟨x, hxC⟩ := hC.nonempty
            have hx_span : M.Spanning {x} := by
              have hcoind : M.Coindep (C \ {x}) := hK.isCircuit.sdiff_singleton_indep hxC
              rw [Matroid.coindep_iff_compl_spanning] at hcoind
              have heq : M.E \ (C \ {x}) = {x} := by
                rw [← hCE]
                ext y
                simp only [Set.mem_sdiff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨hyC, hnot⟩
                  by_contra hne
                  exact hnot ⟨hyC, hne⟩
                · rintro rfl
                  exact ⟨hxC, fun h => h.2 rfl⟩
              rwa [heq] at hcoind
            obtain ⟨y, hyC, hxy⟩ := hCnt.exists_ne x
            have hdep2 : ¬ M.Indep {x, y} := by
              intro h2
              have hcl : y ∈ M.closure {x} := by
                rw [hx_span.closure_eq]; exact hC.subset_ground hyC
              have hx_ind : M.Indep ({x} : Set α) := h2.subset (Set.singleton_subset_iff.mpr (Or.inl rfl))
              have hnot := (hx_ind.insert_indep_iff (e := y)).mp (by
                have heq : insert y ({x} : Set α) = {x, y} := by ext w; simp [or_comm]
                rw [heq]; exact h2)
              rcases hnot with ⟨_, hnc⟩ | hm
              · exact hnc hcl
              · exact hxy (Set.mem_singleton_iff.mp hm)
            obtain ⟨z, hzC, hzx, hzy⟩ : ∃ z ∈ C, z ≠ x ∧ z ≠ y := by
              have hlt : ({x, y} : Set α).ncard < C.ncard := by
                rw [Set.ncard_pair hxy.symm]; omega
              obtain ⟨z, hzC, hznot⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
              exact ⟨z, hzC, fun h => hznot (Or.inl h), fun h => hznot (Or.inr h)⟩
            have hind2 : M.Indep {x, y} :=
              (hC.sdiff_singleton_indep hzC).subset (by
                rintro w (rfl | rfl)
                · exact ⟨hxC, hzx.symm⟩
                · exact ⟨hyC, hzy.symm⟩)
            exact hdep2 hind2
          · obtain ⟨h, hhH⟩ := Set.nonempty_iff_ne_empty.mpr hHemp
            have hhE : h ∈ M.E := hhH.1
            have hhC : h ∉ C := hhH.2
            have hh_nl : M.IsNonloop h := hHind.isNonloop_of_mem hhH
            have hM'fin : (M.contract {h}).E.Finite := hfin.subset Set.sdiff_subset
            have hM'card : (M.contract {h}).E.ncard < n := by
              rw [Matroid.contract_ground, Set.ncard_sdiff_singleton_of_mem hhE]
              have hpos : 0 < M.E.ncard := (Set.ncard_pos hfin).mpr ⟨h, hhE⟩
              omega
            have hK' : (M.contract {h}).IsCocircuit C := by
              rw [Matroid.isCocircuit_def, Matroid.dual_contract, Matroid.delete_isCircuit_iff]
              exact ⟨hK.isCircuit, Set.disjoint_singleton_right.mpr hhC⟩
            by_cases hC' : (M.contract {h}).IsCircuit C
            · have hev := ih (M.contract {h}).E.ncard hM'card (M.contract {h}) hM'fin rfl
                (noU24_contractElem hno h) C C hC' hK'
              rw [Set.inter_self] at hev
              exact hnot_even hev
            · have hM'even : ∀ C₁ K₁ : Set α, (M.contract {h}).IsCircuit C₁ → (M.contract {h}).IsCocircuit K₁ →
                  Even (C₁ ∩ K₁).ncard :=
                fun C₁ K₁ hC₁ hK₁ => ih (M.contract {h}).E.ncard hM'card (M.contract {h}) hM'fin rfl
                  (noU24_contractElem hno h) C₁ K₁ hC₁ hK₁
              exact noU24_odd_circuit_contract_false M hfin hno C hC hodd h hhE hhC hh_nl hM'fin hK' hC' hM'even
        · obtain ⟨C₀, hC₀H, hC₀⟩ := Matroid.Dep.exists_isCircuit_subset (M := M) ⟨hHind, hHE⟩
          obtain ⟨e, heC₀⟩ := hC₀.nonempty
          have heH : e ∈ H := hC₀H heC₀
          have heE : e ∈ M.E := heH.1
          have heC : e ∉ C := heH.2
          have hM'fin : (M.delete {e}).E.Finite := hfin.subset Set.sdiff_subset
          have hM'card : (M.delete {e}).E.ncard < n := by
            rw [Matroid.delete_ground, Set.ncard_sdiff_singleton_of_mem heE]
            have hpos : 0 < M.E.ncard := (Set.ncard_pos hfin).mpr ⟨e, heE⟩
            omega
          have hC' : (M.delete {e}).IsCircuit C := by
            rw [Matroid.delete_isCircuit_iff]
            exact ⟨hC, Set.disjoint_singleton_right.mpr heC⟩
          have he_nl_dual : M.dual.IsNonloop e := by
            rw [Matroid.isNonloop_iff_notMem_loops (by simpa using heE)]
            intro hcoloop
            have hcol : M.IsColoop e := hcoloop
            exact hcol.notMem_isCircuit hC₀ heC₀
          have hK' : (M.delete {e}).IsCocircuit C := by
            rw [Matroid.isCocircuit_def, Matroid.dual_delete, Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
            have he_clH : e ∈ M.closure (H \ {e}) := by
              have hnot := (hC₀.sdiff_singleton_indep heC₀).insert_indep_iff.not.mp (by
                rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem heC₀]; exact hC₀.dep.not_indep)
              have hcl : e ∈ M.closure (C₀ \ {e}) := by
                by_contra hnc; exact hnot (Or.inl ⟨heE, hnc⟩)
              exact M.closure_subset_closure (Set.sdiff_subset_sdiff hC₀H Set.Subset.rfl) hcl
            refine ⟨⟨?_, fun x hx => ⟨hC.subset_ground hx, fun h => heC (h ▸ hx)⟩⟩, fun x hx => ?_⟩
            · intro hind
              rw [he_nl_dual.contractElem_indep_iff] at hind
              exact hK.isCircuit.dep.not_indep (hind.2.subset (Set.subset_insert e C))
            · rw [he_nl_dual.contractElem_indep_iff]
              refine ⟨fun hm => heC hm.1, ?_⟩
              change M.Coindep _; rw [Matroid.coindep_iff_compl_spanning (Set.insert_subset heE (Set.sdiff_subset.trans hC.subset_ground))]
              have hcoind_x : M.Coindep (C \ {x}) := hK.isCircuit.sdiff_singleton_indep hx
              rw [Matroid.coindep_iff_compl_spanning (Set.sdiff_subset.trans hC.subset_ground)] at hcoind_x
              have heq1 : M.E \ (C \ {x}) = insert x H := by
                ext y
                simp only [H, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨hyE, hnot⟩
                  by_cases hyx : y = x
                  · exact Or.inl hyx
                  · exact Or.inr ⟨hyE, fun hyC => hnot ⟨hyC, hyx⟩⟩
                · rintro (rfl | ⟨hyE, hyC⟩)
                  · exact ⟨hC.subset_ground hx, fun h => h.2 rfl⟩
                  · exact ⟨hyE, fun h => hyC h.1⟩
              have heq2 : M.E \ insert e (C \ {x}) = insert x (H \ {e}) := by
                ext y
                simp only [H, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨hyE, hnot⟩
                  by_cases hyx : y = x
                  · exact Or.inl hyx
                  · exact Or.inr ⟨⟨hyE, fun hyC => hnot (Or.inr ⟨hyC, hyx⟩)⟩, fun hye => hnot (Or.inl hye)⟩
                · rintro (rfl | ⟨⟨hyE, hyC⟩, hye⟩)
                  · exact ⟨hC.subset_ground hx, by rintro (rfl | h); exact heC hx; exact h.2 rfl⟩
                  · exact ⟨hyE, by rintro (rfl | h); exact hye rfl; exact hyC h.1⟩
              rw [heq1] at hcoind_x
              rw [heq2, Matroid.spanning_iff_closure_eq (Set.insert_subset (hC.subset_ground hx) (Set.sdiff_subset.trans hHE))]
              refine Set.Subset.antisymm (M.closure_subset_ground _) ?_
              rw [← hcoind_x.closure_eq]
              apply M.closure_subset_closure_of_subset_closure
              rintro y (rfl | hyH)
              · exact M.subset_closure _ (Set.insert_subset (hC.subset_ground hx) (Set.sdiff_subset.trans hHE)) (Or.inl rfl)
              · by_cases hye : y = e
                · subst hye
                  exact M.closure_subset_closure (Set.subset_insert x _) he_clH
                · exact M.subset_closure _ (Set.insert_subset (hC.subset_ground hx) (Set.sdiff_subset.trans hHE)) (Or.inr ⟨hyH, hye⟩)
          have hev := ih (M.delete {e}).E.ncard hM'card (M.delete {e}) hM'fin rfl (noU24_delete hno {e}) C C hC' hK'
          rw [Set.inter_self] at hev
          exact hnot_even hev

theorem wishpool_solution : wishpool_target_prop := by
  intro α M hfin ⟨F, hF⟩
  have hno : NoU24 M := cycleSystem_noU24 M hfin F hF
  exact evenInter_isBinary M hfin (noU24_evenInter_aux M.E.ncard M hfin rfl hno)
