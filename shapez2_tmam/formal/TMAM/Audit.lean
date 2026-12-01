import TMAM

namespace TMAM

private def single : Config := ⟨1, 1, by decide, by decide⟩
private def odd : Config := ⟨3, 1, by decide, by decide⟩
private def two : Config := ⟨2, 3, by decide, by decide⟩

theorem unit_pin : pin spatial (fun _ _ => .N : Skeleton single) ⟨0, by decide⟩ ⟨0, by decide⟩ = .P := by
  decide +kernel

theorem odd_cut_keeps_coordinates :
    let x : Skeleton odd := fun _ _ => .N
    (List.finRange 3).map (cut spatial x .front ⟨0, by decide⟩) = [.N, .empty, .empty] ∧
    (List.finRange 3).map (cut spatial x .back ⟨0, by decide⟩) = [.empty, .N, .N] := by
  decide +kernel

theorem cut_breaks_old_fusion :
    let x : Skeleton two := fun z _ => if z.val == 0 then .C else .empty
    cut spatial x .front ⟨0, by decide⟩ ⟨0, by decide⟩ = .empty := by
  decide +kernel

theorem ordinary_pair_lands_together :
    let x : Skeleton two := fun z q =>
      if z.val == 2 || (z.val == 0 && q.val == 0) then .N else .empty
    (List.finRange 2).map (spatialF x ⟨1, by decide⟩) = [.N, .N] ∧
    (List.finRange 2).map (spatialF x ⟨2, by decide⟩) = [.empty, .empty] := by
  decide +kernel

end TMAM

#print axioms TMAM.fused_connected
#print axioms TMAM.erase_raw
#print axioms TMAM.collapse_erase
#print axioms TMAM.erase_F
#print axioms TMAM.erase_rotate
#print axioms TMAM.erase_cut
#print axioms TMAM.erase_swap
#print axioms TMAM.erase_stack
#print axioms TMAM.erase_pin
#print axioms TMAM.erase_crystallize
#print axioms TMAM.erase_paint
#print axioms TMAM.erase_unary
#print axioms TMAM.erase_binary
#print axioms TMAM.make_erase
#print axioms TMAM.unsupported_pin
#print axioms TMAM.crystal_pin_crystal
#print axioms TMAM.crystal_over_empty_column
#print axioms TMAM.gapped_crystals
#print axioms TMAM.cpc_grounded
#print axioms TMAM.cpc_not_A
#print axioms TMAM.unit_pin
#print axioms TMAM.odd_cut_keeps_coordinates
#print axioms TMAM.cut_breaks_old_fusion
#print axioms TMAM.ordinary_pair_lands_together
#print axioms TMAM.four_half_row_connected
#print axioms TMAM.four_opposite_cover
#print axioms TMAM.component_subset
#print axioms TMAM.components_subset
#print axioms TMAM.adhesionGroups_occupied
#print axioms TMAM.stationaryGroups_subset
#print axioms TMAM.stationaryGroups_greatest
#print axioms TMAM.stationaryGroups_supported
#print axioms TMAM.stationaryGroups_ground
#print axioms TMAM.land_source
#print axioms TMAM.landing_source
#print axioms TMAM.movingLayers_member
#print axioms TMAM.settlement_source
#print axioms TMAM.settlement_column
#print axioms TMAM.settlement_crystal_fixed
#print axioms TMAM.select_origin
#print axioms TMAM.landingHeight_bound
#print axioms TMAM.land_bounded
#print axioms TMAM.settlement_nonascending
#print axioms TMAM.landingHeight_above
#print axioms TMAM.movingLayers_ordered
#print axioms TMAM.land_ordered
#print axioms TMAM.lands_ordered
#print axioms TMAM.lands_above_fixed
#print axioms TMAM.settlement_ordered
#print axioms TMAM.component_contains_seed
#print axioms TMAM.components_cover
#print axioms TMAM.adhesionGroups_cover
#print axioms TMAM.land_all_sources
#print axioms TMAM.settlement_noncrystal_origin
#print axioms TMAM.settlement_unique_origin
#print axioms TMAM.select_settlement_source
#print axioms TMAM.collapse_keeps_noncrystal
#print axioms TMAM.settlement_keeps_fixed
#print axioms TMAM.spatialF_eq_when_all_fixed
#print axioms TMAM.stack_crystal_from_lower
#print axioms TMAM.stack_origin_column
#print axioms TMAM.crystallize_fills
#print axioms TMAM.stack_upper_above_crystal
#print axioms TMAM.made_nonempty
#print axioms TMAM.supportReach_ground_stationary
#print axioms TMAM.grounded_groups_stationary
#print axioms TMAM.grounded_stable
#print axioms TMAM.make_of_spatial_base
#print axioms TMAM.adhesionGroups_crystal_free_single_layer
#print axioms TMAM.supports_descends_single_layers

#print axioms TMAM.reaches_domain
#print axioms TMAM.reach_sublist
#print axioms TMAM.reach_iff
#print axioms TMAM.reach_canonical
#print axioms TMAM.reach_eq_domain_of_all
#print axioms TMAM.connectedIn_trans
#print axioms TMAM.connectedIn_symm
#print axioms TMAM.connected_symmetric
#print axioms TMAM.fused_symmetric
#print axioms TMAM.components_seed
#print axioms TMAM.component_eq_of_shared
#print axioms TMAM.components_disjoint
#print axioms TMAM.adhesionGroups_connectedIn
#print axioms TMAM.adhesionGroups_closed
#print axioms TMAM.movingLayers_disjoint
#print axioms TMAM.lands_unique_destination
#print axioms TMAM.settlement_unique_destination
#print axioms TMAM.landingHeight_blocker
#print axioms TMAM.settlement_preserves_occupied_source
#print axioms TMAM.settlement_identity_of_stable
#print axioms TMAM.lands_support
#print axioms TMAM.crystal_free_all_fixed_of_stable
#print axioms TMAM.stationary_reaches_of_no_trap
#print axioms TMAM.no_suspended_cycle_fixed_reaches
#print axioms TMAM.crystal_free_stationary_reaches_ground
#print axioms TMAM.crystal_free_grounded_of_all_fixed
#print axioms TMAM.crystal_free_stable_iff_grounded
#print axioms TMAM.collapse_lift
#print axioms TMAM.rotate_lift
#print axioms TMAM.stack_lift
#print axioms TMAM.cut_lift
#print axioms TMAM.cut_spatial_confined
#print axioms TMAM.swap_lift
#print axioms TMAM.pin_lift
#print axioms TMAM.crystallize_lift_is_tight
#print axioms TMAM.make_lift_of_tight_constructible
#print axioms TMAM.make_iff_spatialMake_of_tight

#print axioms TMAM.reaches_map
#print axioms TMAM.collapse_eq_raw_when_all_fixed
#print axioms TMAM.lands_retains
#print axioms TMAM.occupied_iff
#print axioms TMAM.spatialF_read_origin
#print axioms TMAM.spatialF_has_origin
#print axioms TMAM.movingLayers_path
#print axioms TMAM.spatialF_fixed_site
#print axioms TMAM.spatialF_moved_support
#print axioms TMAM.adhesionGroup_has_site
#print axioms TMAM.solid_columns_fixed
#print axioms TMAM.collapse_eq_of_solid_columns
#print axioms TMAM.fusionGroups_sites_crystal
#print axioms TMAM.fusionGroups_empty_of_no_crystal
#print axioms TMAM.fusionGroup_covers_vertical_run
#print axioms TMAM.collapse_spatial_exists_F
#print axioms TMAM.collapse_mask_of_separate_fusion
#print axioms TMAM.cell_role_empty_iff
#print axioms TMAM.pinTower_step
#print axioms TMAM.pinTower_make
#print axioms TMAM.groundPins_nonempty
#print axioms TMAM.groundPins_full_make
#print axioms TMAM.cut_groundPins
#print axioms TMAM.groundPin_make
#print axioms TMAM.cut_eq_mask_of_solid_columns
#print axioms TMAM.crystallize_eq_replace_pin
#print axioms TMAM.pin_connectedIn_eq
#print axioms TMAM.stationary_reaches_within_fixed
#print axioms TMAM.group_reaches_of_walk
#print axioms TMAM.walk_of_fixed_group_reaches
#print axioms TMAM.spatialF_walk_of_fixed_paths
#print axioms TMAM.spatialF_walk_of_no_trap
#print axioms TMAM.spatialF_supported_pins
#print axioms TMAM.controllable_stable
#print axioms TMAM.group_support_seed
#print axioms TMAM.settlement_stable_of_no_cycle
#print axioms TMAM.settlement_grounded_of_no_cycle
#print axioms TMAM.crystal_free_spatialF_grounded
#print axioms TMAM.crystal_free_cut_grounded
#print axioms TMAM.crystal_free_pin_grounded

#print axioms TMAM.collapse_read_origin
#print axioms TMAM.collapse_has_origin
#print axioms TMAM.collapse_moved_support
#print axioms TMAM.adhesionGroup_constant
#print axioms TMAM.adhesionGroup_layer_of_no_crystal
#print axioms TMAM.adhesionGroup_gap
#print axioms TMAM.lands_same_row
#print axioms TMAM.settlement_place_row
#print axioms TMAM.unturn_turn
#print axioms TMAM.turn_unturn
#print axioms TMAM.turnCol_injective
#print axioms TMAM.rotate_adjacency
#print axioms TMAM.turnCol_add
#print axioms TMAM.rotate_cancel
#print axioms TMAM.rotate_separates_columns
#print axioms TMAM.walk_of_group_connection
#print axioms TMAM.walk_of_group_reaches
#print axioms TMAM.collapse_walk_of_fixed_paths
#print axioms TMAM.crystal_free_collapse_grounded
#print axioms TMAM.crystal_free_stack_grounded
#print axioms TMAM.grounded_of_walks
#print axioms TMAM.grounded_walk_in
#print axioms TMAM.grounded_rotate
#print axioms TMAM.crystal_free_swap_grounded
#print axioms TMAM.crystal_free_make_grounded
#print axioms TMAM.stack_layer_on_grounded
#print axioms TMAM.remove_top_group_grounded
#print axioms TMAM.crystal_free_make_of_grounded
#print axioms TMAM.crystal_free_spatialMake_iff
#print axioms TMAM.solid_columns_grounded
#print axioms TMAM.make_floorLayer_at_most_one_pin
#print axioms TMAM.make_tight_column
#print axioms TMAM.make_rotate
#print axioms TMAM.tight_constructible
#print axioms TMAM.make_iff_spatialMake

#print axioms TMAM.removeBroken_eq_or_empty
#print axioms TMAM.removeBroken_eq_of_not_member
#print axioms TMAM.collapse_spatial_prepared
#print axioms TMAM.adhesionGroups_eq_of_shared
#print axioms TMAM.adhesionGroup_crosses_level
#print axioms TMAM.settlement_reflects_column_order
#print axioms TMAM.settlement_crystal_group_fixed
#print axioms TMAM.fusionGroups_closed_at_edge
#print axioms TMAM.collapse_supported_pins
#print axioms TMAM.controllable_of_walks
#print axioms TMAM.controllable_walk_in
#print axioms TMAM.grounded_controllable

#print axioms TMAM.ground_pins_fixed
#print axioms TMAM.collapse_preserves_Q
#print axioms TMAM.cut_preserves_Q
#print axioms TMAM.stack_preserves_Q
#print axioms TMAM.pin_preserves_Q
#print axioms TMAM.crystallize_spatial_no_pin
#print axioms TMAM.spatialMake_Q
#print axioms TMAM.make_Q
#print axioms TMAM.cpc_not_make
#print axioms TMAM.supportedPins_iff
#print axioms TMAM.cut_supports_pins
#print axioms TMAM.spatialMake_supportedPins
#print axioms TMAM.collapse_preserves_crystalFoot
#print axioms TMAM.cut_preserves_crystalFoot
#print axioms TMAM.stack_preserves_crystalFoot
#print axioms TMAM.pin_preserves_crystalFoot
#print axioms TMAM.crystallize_crystalFoot
#print axioms TMAM.spatialMake_crystalFoot

#print axioms TMAM.cycle_crosses_support_layer
#print axioms TMAM.four_ring_fusion_barrier
#print axioms TMAM.four_half_no_suspended_cycle
#print axioms TMAM.four_cut_K
#print axioms TMAM.four_swap_K
#print axioms TMAM.four_pin_K_counterexample
#print axioms TMAM.four_pin_counterexample_not_make

#print axioms TMAM.stationary_cell_above
#print axioms TMAM.collapse_occupied_above_retained_crystal
#print axioms TMAM.collapse_preserves_crystal_separators
#print axioms TMAM.collapse_preserves_controllable_prefix
#print axioms TMAM.stack_preserves_K
#print axioms TMAM.controllable_rotate
#print axioms TMAM.crystallize_grounded
#print axioms TMAM.four_closure_K_of_pin

#print axioms TMAM.pinInput_preserves_pinPrefix
#print axioms TMAM.collapse_preserves_crystalBridge
#print axioms TMAM.pin_preserves_crystalBridge
#print axioms TMAM.cut_preserves_crystalBridge
#print axioms TMAM.stack_preserves_crystalBridge
#print axioms TMAM.spatialMake_crystalBridge
#print axioms TMAM.admissible_iff_column_rules
#print axioms TMAM.spatialMake_implies_A
#print axioms TMAM.make_implies_A

#print axioms TMAM.pin_barrier_blocks_deletion
#print axioms TMAM.four_pin_bad_barrier
#print axioms TMAM.supportRoot_four_K
#print axioms TMAM.spatialMake_supportTail
#print axioms TMAM.pin_crystal_origin
#print axioms TMAM.supportTail_crystal_origin
#print axioms TMAM.pin_preserves_K_of_full_lift
#print axioms TMAM.four_pin_pair_protects_lower
#print axioms TMAM.support_reaches_below_crystal_cap
#print axioms TMAM.support_reaches_below_unique_crystal

#print axioms TMAM.support_subset_stationary_reaches
#print axioms TMAM.support_subset_relabel
#print axioms TMAM.collapse_preserves_support_subset
#print axioms TMAM.support_subset_preserve_stack
#print axioms TMAM.support_subset_lift_pin
#print axioms TMAM.support_subset_below_cap
#print axioms TMAM.support_subset_preserve_rotate
#print axioms TMAM.pin_crystal_origin_unbroken
#print axioms TMAM.pin_preserves_fusion_component
#print axioms TMAM.four_bad_barrier_has_double_above
#print axioms TMAM.kTail_controllable
#print axioms TMAM.kTail_crystal_origin
#print axioms TMAM.fusion_survives_kTail
#print axioms TMAM.pin_protects_crystal_support
#print axioms TMAM.kTail_propagate_cert_of_pair
#print axioms TMAM.four_kTail_pin_K_of_root_certificates
#print axioms TMAM.four_kTail_pin_K
#print axioms TMAM.spatialMake_four_K_tail
#print axioms TMAM.narrow_crystal_support_certificates
#print axioms TMAM.supportRoot_fragment_cert
#print axioms TMAM.four_closure_K
#print axioms TMAM.make_four_K
#print axioms TMAM.collapse_projected_moved_support
#print axioms TMAM.stack_layer_on_fixed_lower
#print axioms TMAM.stackAppend_preserves_spatialMake
#print axioms TMAM.stackAppend_preserves_K
#print axioms TMAM.columnPrefix_refl
#print axioms TMAM.columnPrefix_trans
#print axioms TMAM.columnPrefix_keeps
#print axioms TMAM.columnPrefix_delta_crystal_free
#print axioms TMAM.appendableDelta_trans
#print axioms TMAM.stack_lower_fixed
#print axioms TMAM.columnPrefix_stack
#print axioms TMAM.appendableDelta_stack
#print axioms TMAM.stackAppend_iff_appendable
#print axioms TMAM.columnPrefix_rotate
#print axioms TMAM.appendableDelta_rotate
#print axioms TMAM.stackAppend_rotate_of_K
#print axioms TMAM.stackAppend_crystal_source
#print axioms TMAM.tailForm_pin_le_crystal
#print axioms TMAM.stackAppend_columnPrefix
#print axioms TMAM.ex21_grounded
#print axioms TMAM.ex21_in_K_and_A
#print axioms TMAM.cut_idempotent_of_confined_K
#print axioms TMAM.swap_back_eq_front
#print axioms TMAM.four_swap_rootFamily
#print axioms TMAM.pin_nonempty_of_K
#print axioms TMAM.tailForm_preserves_spatialMake
#print axioms TMAM.tailForm_rotate_of_pin
#print axioms TMAM.spatialMake_four_tailForm_of_rotate_pin
#print axioms TMAM.ex21_no_positive_tail
#print axioms TMAM.witness4l_make
#print axioms TMAM.witness5l_make
#print axioms TMAM.witness4l_no_zero_pin
#print axioms TMAM.witness5l_no_zero_pin
#print axioms TMAM.ex21_no_zero_tail
#print axioms TMAM.spatialMake_four_last_append
#print axioms TMAM.ex21_not_make
#print axioms TMAM.ex21_strict_gap
#print axioms TMAM.collapse_at_row_moved_support
#print axioms TMAM.collapse_relabel
#print axioms TMAM.fusion_touches_relabel
#print axioms TMAM.collapse_rotate
#print axioms TMAM.rotate_pin
#print axioms TMAM.tailForm_rotate
#print axioms TMAM.spatialMake_four_tailForm
#print axioms TMAM.tailForm_pin_le_column_cap
#print axioms TMAM.pin_clock_prefix_grounded
#print axioms TMAM.four_tailForm_bound_top
#print axioms TMAM.four_tailForm_depth_bound
#print axioms TMAM.removeBroken_relabel
#print axioms TMAM.witnessPlan_matches
#print axioms TMAM.spatialMake_mirror4
#print axioms TMAM.four_half_of_corners
#print axioms TMAM.four_admissible_gaps_le_one
#print axioms TMAM.four_suspended_columns_le5
#print axioms TMAM.four_simple_corner_make_le5
#print axioms TMAM.four_pin_corner_make_le5
#print axioms TMAM.four_half_make_iff_le5
#print axioms TMAM.four_half_make_iff_4l
#print axioms TMAM.four_half_make_iff_5l
#print axioms TMAM.make_four_half_iff_le5
