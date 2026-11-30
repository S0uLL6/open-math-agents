"""Check the odd-exponent theorem against pinned source definitions and ancestor proofs.

Run `python verify.py /path/to/formal-conjectures` on Linux with pinned Lake on PATH.
"""
import argparse
import hashlib
import json
import re
import os
from pathlib import Path
import resource
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('formal_conjectures', type=Path)
args = parser.parse_args()
fc = args.formal_conjectures.resolve()
source = Path(__file__).resolve().parent
modules = ['SeedCharge', 'SeedResidue', 'CyclotomicLayers', 'SeedWeight', 'OddBoundFromBalance',
           'RootSize', 'LargeWitnesses', 'PrimePowerBudget']
imports = []
bodies = []
for name in modules:
    lines = (source / f'{name}.lean').read_text().splitlines()
    for line in lines:
        if line.startswith('public import Mathlib.') and line not in imports:
            imports.append(line)
    start = lines.index('namespace Erdos1052SeedBudget')
    bodies.append(f'-- {name}.lean\n' + '\n'.join(lines[start:]))

# Extract complete Lean definitions and proof bodies, avoiding the unrelated imports
# and unsolved conjectures brought in by the project's umbrella module.
def declarations(path, digest, names):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f'Unexpected pinned source at {path}')
    text = data.decode()
    pattern = r'^(?:(?:protected |private )?(?:def|theorem|lemma) (\w+)|(?:set_option|namespace|end)\b)'
    matches = list(re.finditer(pattern, text, re.M))
    spans = {a[1]: text[a.start():b.start()].rstrip() for a, b in zip(matches, matches[1:]) if a[1]}
    return '\n\n'.join(spans[name].split('\n/-')[0].strip() for name in names)

definitions = declarations(
    fc / 'FormalConjectures/ErdosProblems/1052.lean',
    'f845b976f10ea528f28b6b561b7d074fd76d34734cd5eeb77e3b7dee8397e1d4',
    ['properUnitaryDivisors', 'IsUnitaryPerfect'])
# The pinned file puts both definitions in an @[expose] public section.
definitions = definitions.replace('def properUnitaryDivisors ', '@[expose] def properUnitaryDivisors ').replace(
    'def IsUnitaryPerfect ', '@[expose] def IsUnitaryPerfect ')
ancestor_name = 'OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1'
ancestor = declarations(
    source.parents[2] / 'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean',
    '6e641f7ea1c14b4936014ba3273024c044e5ba56d3abe0eff90f729e6b4518ef',
    ('mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect '
     'factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv '
     'eq_ppart_of_mem_udiv sum_udiv_eq_prod prod_primeFactors_pow_self prod_eq_two_mul S_mem S_sq '
     'facts kernel_balance two_dvd_of_isUnitaryPerfect filter_mem_singleton kernel_balance_one').split())
bodies.insert(0, f'namespace Erdos1052\n{definitions}\nend Erdos1052\n'
                 f'namespace {ancestor_name}\n{ancestor}\nend {ancestor_name}')
entry = (source / 'UnitaryPerfect.lean').read_text()
bodies.append('namespace Erdos1052SeedBudget' + entry.split('\nnamespace Erdos1052SeedBudget', 1)[1])
imports.extend('public import Mathlib.' + module for module in [
    'NumberTheory.Divisors', 'Algebra.BigOperators.Ring.Finset', 'Tactic.NormNum.Prime',
    'Tactic.Linarith', 'Data.Nat.Factorization.Divisors', 'NumberTheory.Padics.PadicVal.Basic'])

lake = shutil.which('lake')
if not lake:
    raise SystemExit('Lake is required on PATH')
env = dict(os.environ, LEAN_NUM_THREADS='1', OMP_NUM_THREADS='1', MALLOC_ARENA_MAX='1',
           MIMALLOC_ARENA_RESERVE='16384', MIMALLOC_ARENA_EAGER_COMMIT='0', MIMALLOC_RESERVE_OS_MEMORY='0')
if (fc / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.33.1':
    raise SystemExit('Expected pinned Lean 4.33.1')
packages = json.loads((fc / 'lake-manifest.json').read_text())['packages']
mathlib = next(p for p in packages if p['name'] == 'mathlib')
if mathlib['rev'] != '0df444a360eaa60ab8c11dca51a86af692955474':
    raise SystemExit('Unexpected Mathlib revision')
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})

def read_command(*cmd):
    return subprocess.check_output(cmd, cwd=fc, env=env, text=True).strip()

prefix = Path(read_command(lake, 'env', 'lean', '--print-prefix'))
env['LEAN_PATH'] = read_command(lake, 'env', 'printenv', 'LEAN_PATH')
limit = 4 * 1024 ** 3

def cap_memory():
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

def forest_body(filename):
    text = (source / filename).read_text()
    return 'namespace Erdos1052SeedBudget' + text.split('\nnamespace Erdos1052SeedBudget', 1)[1]

forest_source = (source / 'SixPotential.lean').read_text()
forest_imports = [line for line in forest_source.splitlines() if line.startswith('public import Mathlib.')]
forest_imports += ['public import Mathlib.Tactic.Tauto', 'public import Mathlib.NumberTheory.Divisors']
forest_ancestors = declarations(
    source.parents[2] / 'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean',
    '6e641f7ea1c14b4936014ba3273024c044e5ba56d3abe0eff90f729e6b4518ef',
    ['tail_bound', 'mersenne_small', 'two_pow_of_no_odd_prime', 'exists_child', 'two_mul_le'])
forest = [forest_body('SixPotential.lean'),
          f'namespace {ancestor_name}\n{forest_ancestors}\nend {ancestor_name}',
          forest_body('ForestProduct.lean')]
common = list(dict.fromkeys(imports + forest_imports))
modules = [
    ('SeedDirect', common, [], bodies[:6] + bodies[-1:], ['unitaryPerfect_odd_at_most_three']),
    ('SeedForest', forest_imports, [], forest, ['ForestSix.forest_budget_product', 'ForestSix.capped_two_budget_bound', 'ForestSix.six_budget_bound', 'ForestSix.Cutoff.tail_cutoff']),
    ('SeedSeventeen', forest_imports, ['SeedForest'], [forest_body('Seventeen.lean')], ['ForestSix.Seventeen.absent_bound', 'ForestSix.Seventeen.absent_bound_cases']),
    ('SeedWitness', common, ['SeedDirect'], bodies[6:-1], ['large_seed_witnesses']),
    ('SeedAbundance', common, ['SeedWitness'], [forest_body('SeedAbundance.lean')], ['progression_product_bound', 'seed_product_bound', 'seed_product_million']),
    ('SeedCount', common, ['SeedAbundance','SeedForest'], [forest_body('NonseedCount.lean')], ['bounded_product_gap','seed_product_eventual']),
    ('SeedFamily', common + ['public import Mathlib.NumberTheory.Multiplicity'], ['SeedDirect', 'SeedForest', 'SeedSeventeen', 'SeedWitness', 'SeedAbundance'],
     [forest_body('PrimePowerFamily.lean')], ['fortyseven_or_fiftythree_registered', 'odd_seed_named_capacity', 'odd_joint_ten', 'high_power_divisor_ten', 'nonseed_abundance_registered', 'odd_joint_capacity', 'high_power_divisor_registered', 'odd_seed_capacity_registered', 'odd_exponent_eleven', 'sharp_prime_power_registered', 'seventeen_registered', 'balance_after_seventeen', 'parent_of_seventeen', 'finite_budget_registered', 'three_small_primes_registered', 'finite_parents_registered', 'terminal_cut', 'large_seed_successor_cost', 'rough_seed_weight_registered', 'rough_divisor_weight_registered',
      'prime_divisor_bound_registered', 'prime_power_bound_registered']),
    ('SeedSupport', common, ['SeedFamily', 'SeedCount'], [forest_body('NonseedSupport.lean')],
     ['successor_residues', 'bounded_successor_count_registered', 'residual_card_from_uncharged',
      'bounded_nonseed_count_registered']),
]
modules.append(('SeedChains', common, ['SeedSupport'], [forest_body('ForestChains.lean')],
                ['mem_terminalVertices', 'forest_card_from_chains', 'terminal_count_registered', 'chain_count_registered']))
modules.append(('SeedWindow', common, ['SeedChains'], [forest_body('FiniteWindow.lean')],
                ['uniform_residual_tail','polynomial_residual_tail','finite_extension_registered','residual_finite_window','successor_finite_window']))
modules.append(('SeedExplicit', common, ['SeedWindow'], [forest_body('ExplicitCard.lean')],
                ['extend_by_denominator','explicit_residual_exponent','explicit_successor_exponent']))
modules.append(('SeedMultiplicity', common + ['public import Mathlib.NumberTheory.ArithmeticFunction.Misc', 'public import Mathlib.Data.Int.NatAbs'],
                ['SeedChains'], [forest_body('SeedMultiplicity.lean')],
                ['odd_multiplier_seed_factors','seed_factor_count_from_leaves','odd_multiplier_registered','divisor_count_seed','odd_divisor_count_registered','mersenne_infinite_of_unbounded_divisors']))
target_namespace = 'OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1'
target_body = declarations(source.parents[2] / "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean",
                           '17a5e828a42f69ba4e5207ca66ab3128c6398b4a930fe0acc64d0d74f4983ed4', ['H3'])
modules.append(('SeedExactCriterion', common, ['SeedChains'],
                [f'namespace {target_namespace}\n{target_body}\nend {target_namespace}', forest_body('ExactCriterion.lean')],
                ['exact_H3_iff_uncharged_count','exact_H3_iff_successor_count', 'exact_H3_iff_depth_and_mersenne_leaves']))
modules.append(('SeedLimit', common + ['public import Mathlib.Order.Filter.Ultrafilter.Basic'],
                ['SeedExactCriterion', 'SeedWindow'], [forest_body('LimitForest.lean')],
                ['exact_failure_iff_recurring_supports','recurring_infinite_forest','exact_of_no_infinite_forest']))
modules.append(('SeedRay', common + ['public import Mathlib.Data.Fintype.Pigeonhole'],
                ['SeedLimit'], [forest_body('DyadicRay.lean')],
                ['no_periodic_prime_ray','no_bounded_ray_remainders','no_rational_ray_slope','ray_product_no_rational_sup','infinite_forest_not_one_ray']))
modules.append(('SeedDecomposition', common, ['SeedRay'], [forest_body('RayDecomposition.lean')],
                ['recurring_simple_successors','eventually_dyadic_parents','exact_failure_mersenne_or_two_rays','finite_ray_partition','joint_ray_rational_sup']))
modules.append(('SeedConsecutive', common + ['public import Mathlib.Data.Nat.Nth'], ['SeedRay'],
                [forest_body('Consecutive.lean')],
                ['infinite_consecutive_breaks','bounded_consecutive_breaks','exact_H3_iff_consecutive_breaks']))
modules.append(('SeedRecurring', common, ['SeedDecomposition'], [forest_body('RecurringSeed.lean')],
                ['bounded_recurring_seed_divisors','nested_seeds_force_mersenne_forest','odd_prime_powers_force_mersenne_forest']))
modules.append(('SeedFrontier', common, ['SeedDecomposition'], [forest_body('RayFrontier.lean')], ['joint_ray_next_prime','recurring_frontier_bound','finite_mersenne_polynomial_gaps']))
modules.append(('SeedSeven', common, ['SeedDecomposition'], [forest_body('SevenModTwentyFour.lean')],
                ['recurring_seven_mod_twentyfour','bounded_seven_mod_twentyfour','seven_mod_twentyfour_window','exact_H3_iff_prime_factor_count','exact_H3_iff_seven_mod_twentyfour']))
modules.append(('SeedMarkedGaps', common + ['public import Mathlib.FieldTheory.Finite.Basic'],
                ['SeedSeven','SeedFrontier'], [forest_body('MarkedGaps.lean')], ['ray_seven_within_period','recurring_seven_gap']))
modules.append(('SeedStarts', common, ['SeedSeven'], [forest_body('DoublingStarts.lean')], ['doubling_starts_prefix_bound','doubling_starts_bound']))
modules.append(('SeedDoublingBound', common + ['public import Mathlib.FieldTheory.Finite.Basic'], ['SeedStarts','SeedExplicit'], [forest_body('DoublingExponent.lean')], ['doubling_origin','explicit_seven_exponent','effective_seven_window']))
modules.append(('SeedTerminal', common, ['SeedDoublingBound','SeedAbundance'], [forest_body('TerminalRuns.lean')], ['terminal_run_order','interior_seven_rough_window','off_progression_abundance','terminal_relative_order','terminal_core_count','terminal_factor_alternative','terminal_layer_budget']))
modules.append(('SeedInterior', common, ['SeedTerminal','SeedMultiplicity'], [forest_body('InteriorCriterion.lean')], ['interior_dyadic_bound','interior_cofactor_bound','exact_H3_iff_interior_and_mersenne']))
modules.append(('SeedMersenneTerminal', common, ['SeedInterior'], [forest_body('MersenneTerminal.lean')], ['mersenne_terminal_short_period','no_terminal_mersenne_of_full_order','full_order_exponent_bound','mersenne_layer_count']))
modules.append(('SeedPeriodGaps', common + ['public import Mathlib.NumberTheory.Fermat', 'public import Mathlib.FieldTheory.Finite.Basic'], ['SeedMersenneTerminal'], [forest_body('PeriodGaps.lean')], ['affine_prime_gaps','at_most_one_on_layer','empty_mersenne_layers','third_order_height','third_order_exponent_bound']))
modules.append(('SeedMissing', common + ['public import Mathlib.NumberTheory.Multiplicity'], ['SeedPeriodGaps'], [forest_body('MissingLayers.lean')], ['unmatched_seed_bound','unmatched_mono','unconditional_empty_layers','interior_tower_height','interior_distinct_cofactor','odd_interior_bound','exact_H3_iff_interior_and_distinct_even']))
modules.append(('SeedCells', common + ['public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity'], ['SeedMissing'], [forest_body('EvenCells.lean')], ['cell_residue','sum_unmatched_cells','bounded_shift_count','four_times_odd_root','eight_mersenne_count','failure_forces_fixed_shift']))
modules.append(('SeedActual', common, ['SeedCells'], [forest_body('ActualRuns.lean')], ['non_mersenne_starts','exceptional_seed_runs','four_run_count']))
modules.append(('SeedRunAbundance', common, ['SeedActual'], [forest_body('RunAbundance.lean')], ['run_telescope','complete_starts_large','complete_run_product','registered_run_min_shift','complete_start_exponent','all_complete_abundance','stripped_run_abundance']))
modules.append(('SeedRunResidues', common, ['SeedRunAbundance'], [forest_body('RunResidues.lean')], ['run_one_mod_five','run_one_mod_eleven','exceptional_weight_budget','high_exponent_factor_budget','run_one_mod_thirteen','high_mod_three_factor_budget','registered_even_split','four_character_budget']))
modules.append(('SeedRunCharacters', common, ['SeedRunResidues'], [forest_body('RunCharacters.lean')], ['four_mod_three_factor_budget','four_mod_five_factor_budget','even_distinct_residue_count','exact_H3_iff_interior_and_residue_fifteen','even_joint_factor_budget','even_one_mod_fortyfive','exact_H3_iff_interior_and_residue_fortyfive']))
modules.append(('SeedLayerStart', common, ['SeedRunCharacters'], [forest_body('LayerStart.lean')], ['pure_layer_start']))
modules.append(('SeedInteriorOnly', common + ['public import Mathlib.Data.Nat.Squarefree'], ['SeedLayerStart'], [forest_body('InteriorOnly.lean')], ['complete_length_unique','even_interior_cofactor_count','exact_H3_iff_interior_only','mixed_square_shifted_run_divides','mixed_square_run_divides','mixed_square_has_exceptional_root']))
modules.append(('SeedComponents', common, ['SeedInteriorOnly'], [forest_body('Components.lean')], ['componentRoot_mem', 'seed_component_balance', 'componentCost_mul', 'componentCost_mono', 'component_bounds']))
modules.append(('SeedComponentLayers', common, ['SeedComponents'], [forest_body('ComponentLayers.lean')], ['component_near_power', 'subseed_cost', 'layer_costs']))
modules.append(('SeedPureComponents', common, ['SeedComponentLayers'], [forest_body('PureComponents.lean')], ['component_abundance', 'pure_component_layer']))
modules.append(('SeedExponentShape', common, ['SeedPureComponents'], [forest_body('ExponentShape.lean')], ['odd_subseed_saturates', 'saturated_extension', 'registered_odd_prime_or_semiprime', 'registered_odd_factor_count']))
modules.append(('SeedEvenShape', common, ['SeedExponentShape'], [forest_body('EvenShape.lean')], ['componentCost_seventeen', 'registered_even_cofactor_two']))
modules.append(('SeedSeedDescent', common, ['SeedEvenShape'], [forest_body('SeedDescent.lean')], ['descend_single_prime', 'descend_fermat_or_wagstaff']))
modules.append(('SeedRawRegistration', common, ['SeedSeedDescent'], [forest_body('RawRegistration.lean')], ['registered_of_unitary']))
modules.append(('SeedDescentCore', common, ['SeedRawRegistration'], [forest_body('DescentCore.lean')], ['no_single_step_at_multiple_three', 'registered_descent_core', 'exact_H3_iff_descent_core']))
modules.append(('SeedMultipleSeed', common, ['SeedDescentCore'], [forest_body('MultipleSeed.lean')], ['two_roots_of_no_step', 'exact_H3_iff_two_seed_roots', 'interior_uniform_bound', 'exact_H3_iff_two_root_interior']))
modules.append(('SeedCostSplit', common, ['SeedMultipleSeed'], [forest_body('CostSplit.lean')], ['total_component_cost', 'low_component_abundance', 'no_cost_two_near_power', 'subseed_seven_or_fourteen', 'proper_odd_subseed_cost']))
modules.append(('SeedHalfForest', common, ['SeedCostSplit'], [forest_body('HalfForest.lean')], ['proper_odd_subseed_balance', 'coprime_odd_components_disjoint', 'HalfForest.component_admissible']))
half_imports = [line for line in (source / 'HalfComputation.lean').read_text().splitlines()
                if line.startswith('public import Mathlib.')]
modules.append(('SeedHalfLite', half_imports, [], [forest_body('HalfComputation.lean')], ['HalfForest.close_split']))
modules.append(('SeedHalfSearch', common, ['SeedHalfForest', 'SeedHalfLite'], [forest_body('HalfSearch.lean')], ['HalfForest.powResidue_eq', 'HalfForest.eligible_next']))
modules.append(('SeedHalfWindow', common, ['SeedHalfSearch'], [forest_body('HalfWindow.lean')], ['HalfForest.prefix_in_window', 'HalfForest.search_open_of_actual']))
half_previous = 'SeedHalfLite'
for file in sorted((source / 'HalfTableParts').glob('Part*.lean')):
    name = 'SeedHalf' + file.stem
    modules.append((name, half_imports, [half_previous], [forest_body(file.relative_to(source))], []))
    half_previous = name
modules.append(('SeedHalfTable', half_imports, [half_previous], [forest_body('HalfTable.lean')], ['HalfForest.finite_half_exclusion']))
modules.append(('SeedHalfCertificate', common, ['SeedHalfWindow', 'SeedHalfTable'], [forest_body('HalfCertificate.lean')], ['HalfForest.absent_seventeen_half_exclusion', 'odd_distinct_semiprime_has_small_factor']))
modules.append(('SeedSmallFactor', common + ['public import Mathlib.NumberTheory.LucasPrimality'], ['SeedHalfCertificate'], [forest_body('SmallFactor.lean')], ['SmallFactor.only_three', 'odd_exponent_three_forms']))
modules.append(('SeedHalfGap', common, ['SeedSmallFactor'], [forest_body('HalfGap.lean')], ['HalfForest.two_sided_exclusion']))
modules.append(('SeedTripleFactor', common, ['SeedHalfGap'], [forest_body('TripleFactor.lean')], ['triple_factor_bound', 'exact_H3_iff_even_prime_square']))
modules.append(('SeedSquareFactor', common, ['SeedTripleFactor'], [forest_body('SquareFactor.lean')], ['admissible_erase_seed', 'complementary_root_bound', 'square_complement_order', 'square_two_mod_three_bound', 'square_pure_residues', 'exact_H3_iff_even_prime_pure_square']))
modules.append(('SeedBoundaryTail', common, ['SeedSquareFactor'], [forest_body('BoundaryTail.lean')], ['abundance_le_bottom', 'truncated_pure_component']))
modules.append(('SeedPrefixTail', common, ['SeedBoundaryTail'], [forest_body('PrefixTail.lean')],
                ['erased_component_cap', 'pure_layer_five_vertices', 'pure_layer_seven_vertices']))
modules.append(('SeedPureParent', common, ['SeedBoundaryTail'], [forest_body('PureParent.lean')], ['pure_layer_parent', 'layer_positive_of_congruences', 'dyadic_obstruction', 'dyadic_layer_positive', 'dyadic_base_seven']))
modules.append(('SeedDyadicCofactor', common, ['SeedPureParent', 'SeedEvenShape'], [forest_body('DyadicCofactor.lean')], ['dyadic_cofactor_at_most_one', 'obstruction_at_layer', 'dyadic_no_prime_fifth', 'higher_even_exponent_shape']))
modules.append(('SeedCubicLayer', common, ['SeedDyadicCofactor'], [forest_body('CubicLayer.lean')], [
    'free_cubic_run', 'cubic_layer_odd_quotient', 'cubic_layer_positive', 'every_cubic_layer_positive',
    'higher_even_no_nine', 'registered_nine_excluded']))
modules.append(('SeedLayerLeaves', common, ['SeedPureComponents'], [forest_body('LayerLeaves.lean')],
                ['pure_layer_leaf_budget']))
modules.append(('SeedComponentBranches', common, ['SeedLayerLeaves'], [forest_body('ComponentBranches.lean')],
                ['component_branch_count', 'single_leaf_no_branch', 'pure_layer_root_multiplicity']))
modules.append(('SeedSingleLeafDescent', common, ['SeedComponentBranches', 'SeedPureParent'],
                [forest_body('SingleLeafDescent.lean')], ['pure_layer_two_leaves']))
modules.append(('SeedMixedSquarePrimes', common, ['SeedDyadicCofactor'], [forest_body('MixedSquarePrimes.lean')],
                ['mixed_square_required_primes', 'mixed_square_parent_sieve']))
modules.append(('SeedMixedSquareResidues', common, ['SeedDyadicCofactor'], [forest_body('MixedSquareResidues.lean')], ['mixed_square_residues']))
modules.append(('SeedFourCofactor', common, ['SeedDyadicCofactor'], [forest_body('FourCofactor.lean')], ['two_positive_layers', 'four_no_prime_ninth']))
modules.append(('SeedFourDistinct', common, ['SeedFourCofactor'], [forest_body('FourDistinct.lean')], ['component_four_forest_cap', 'component_four_cap', 'four_cofactor_at_most_one']))
modules.append(('SeedFourMultiplicity', common, ['SeedFourCofactor'], [forest_body('FourMultiplicity.lean')], ['four_no_prime_fifth']))
modules.append(('SeedNoCube', common, ['SeedDyadicCofactor'], [forest_body('NoCube.lean')], ['dyadic_no_prime_cube']))
modules.append(('SeedEvenCofactorShape', common, ['SeedFourDistinct', 'SeedFourMultiplicity', 'SeedNoCube'], [forest_body('EvenCofactorShape.lean')], ['even_cofactor_shape']))
modules.append(('SeedSevenSearch', half_imports, ['SeedHalfLite'], [forest_body('SevenSearch.lean')], ['SevenWindow.close_split']))
modules.append(('SeedSevenForest', common, ['SeedSquareFactor', 'SeedSevenSearch'], [forest_body('SevenForest.lean')], ['SevenWindow.component_admissible', 'SevenWindow.eligible_next']))
modules.append(('SeedSevenCoverage', common, ['SeedSevenForest', 'SeedChains'], [forest_body('SevenCoverage.lean')], ['SevenWindow.prefix_card_cap', 'SevenWindow.prefix_near', 'SevenWindow.search_near']))
modules.append(('SeedSevenCertificate', common, ['SeedSevenCoverage'], [forest_body('SevenCertificate.lean')], ['SevenWindow.two_sided_exclusion']))
modules.append(('SeedSquareWindow', common, ['SeedSevenCertificate', 'SeedDyadicCofactor'], [forest_body('SquareWindow.lean')], ['seven_subfactor_bound_of_table', 'odd_subfactor_bound_of_table', 'mixed_even_height_sharp_of_table', 'mixed_even_height_of_table', 'exact_H3_iff_even_prime_of_table']))
fermat_dependencies = ['SeedSquareWindow']
fermat14_previous = 'SeedSmallFactor'
for index, last_prime in enumerate((1439, 761145015334071629, 5227, 23, 38754263451554089)):
    part = f'Fermat14Prime{index}'
    modules.append(('Seed' + part, common + ['public import Mathlib.NumberTheory.LucasPrimality'],
                    [fermat14_previous], [forest_body(part + '.lean')], [f'Fermat14Arithmetic.pr{last_prime}']))
    fermat14_previous = 'Seed' + part
modules.append(('SeedFermat14Arithmetic', common, [fermat14_previous],
                [forest_body('Fermat14Arithmetic.lean')], ['Fermat14Arithmetic.obstruction_certificate']))
for file in sorted(source.glob('FermatHeight[0-9]*.lean')):
    name = 'Seed' + file.stem
    proof_input = 'SeedFermat14Arithmetic' if file.stem == 'FermatHeight14' else 'SeedSmallFactor'
    modules.append((name, common + ['public import Mathlib.NumberTheory.LucasPrimality'],
                    [proof_input], [forest_body(file.name)], [file.stem + '.excluded_heights']))
    fermat_dependencies.append(name)
modules.append(('SeedFermatHeight', common, fermat_dependencies, [forest_body('FermatHeight.lean')],
                ['fermat_height_exclusions', 'dyadic_height_shortlist', 'mixed_even_shortlist_of_table', 'mixed_even_only_four_of_table']))
modules.append(('SeedMixedSquareSmall', common, ['SeedMixedSquarePrimes', 'SeedCubicLayer', 'SeedFermatHeight',
                    'SeedPrefixTail'], [forest_body('MixedSquareSmall.lean')],
                ['mixed_square_small_prime_shortlist', 'mixed_square_small_prime_shortlist_of_table',
                 'mixed_square_no_small_prime', 'mixed_square_no_small_prime_of_table']))
modules.append(('SeedThreeExponent', common, ['SeedFermatHeight', 'SeedCubicLayer'], [forest_body('ThreeExponent.lean')],
                ['three_divides_exponent_shape', 'three_divides_bound_of_table']))
modules.append(('SeedTableShapes', common, ['SeedFermatHeight', 'SeedEvenCofactorShape', 'SeedThreeExponent'],
                [forest_body('TableShapes.lean')], ['even_exponent_shape_of_table',
                 'exact_H3_iff_three_shapes_of_table', 'three_divides_sharp_bound_of_table',
                 'four_large_prime_layer_free', 'four_large_prime_layers', 'four_large_cofactor_exponents',
                 'exact_H3_iff_large_shapes_of_table']))
modules.append(('SeedNearbyMersenne', common, ['SeedPrefixTail', 'SeedTableShapes'],
                [forest_body('NearbyMersenne.lean')], ['seventh_vertex_factor', 'pure_layer_nearby_mersenne',
                 'four_square_nearby_mersenne_of_table', 'exact_H3_iff_nearby_mersenne_shapes_of_table']))
modules.append(('SeedNearbyRayExit', common, ['SeedNearbyMersenne', 'SeedInteriorOnly', 'SeedPureParent'],
                [forest_body('NearbyRayExit.lean')],
                ['four_square_nearby_ray_exit', 'four_square_nearby_leaf_supplier',
                 'four_square_first_ray_supplier_of_table']))
modules.append(('SeedSquareRootScale', common + ['public import Mathlib.Algebra.Order.Field.GeomSum'],
                ['SeedComponentBranches', 'SeedInteriorOnly'], [forest_body('SquareRootScale.lean')],
                ['pure_layer_affine_below_square', 'even_square_cell_root_spacing',
                 'four_square_free_root_lower', 'four_square_free_root_mass',
                 'four_square_free_root_abundance', 'four_square_free_internal_excess']))
modules.append(('SeedSevenProductScan', half_imports, ['SeedSevenSearch'],
                [forest_body('SevenProductScan.lean')], ['SevenWindow.candidates_subset_productScan']))
seven_previous = 'SeedSevenSearch'
for file in sorted((source / 'SevenTableParts').glob('Part*.lean')):
    name = 'SeedSeven' + file.stem
    dependencies = [seven_previous]
    if 'import SeedBudget.SevenProductScan\n' in file.read_text():
        dependencies.append('SeedSevenProductScan')
    modules.append((name, half_imports, dependencies, [forest_body(file.relative_to(source))], []))
    seven_previous = name
with tempfile.TemporaryDirectory() as directory:
    temp = Path(directory)
    env['LEAN_PATH'] = str(temp) + os.pathsep + env['LEAN_PATH']
    for name, external_imports, dependencies, declarations_, audited in modules:
        proof = temp / f'{name}.lean'
        preamble = 'module\n' + '\n'.join(external_imports) + '\n'
        # Ask Lake for the pinned dependency metadata. Point the additional imports
        # only at compiled modules from this same fresh, constrained run.
        proof.write_text(preamble)
        setup = json.loads(read_command(lake, '--no-build', 'setup-file', str(proof)))
        setup['name'] = name
        for dep in dependencies:
            setup['importArts'][dep] = [[str(temp / f'{dep}.olean')], []]
        metadata = temp / f'{name}.json'
        metadata.write_text(json.dumps(setup))
        local_imports = ''.join(f'public import {dep}\n' for dep in dependencies)
        targets = [f'Erdos1052SeedBudget.{short}' for short in audited]
        proof.write_text(preamble + local_imports + 'public section\n' + '\n'.join(declarations_)
                         + '\n' + '\n'.join(f'#print axioms {target}' for target in targets) + '\n')
        elaboration = ['-DElab.async=false'] if name.startswith('SeedSevenPart') else []
        run = subprocess.run([str(prefix / 'bin' / 'lean'), '-j1', *elaboration, '-s4096', '-M4096',
                              '-R', str(temp), f'--setup={metadata}', '-o', str(temp / f'{name}.olean'),
                              str(proof)], cwd=temp, env=env, capture_output=True, text=True,
                             preexec_fn=cap_memory)
        print(run.stdout, end='', flush=True)
        print(run.stderr, end='', flush=True)
        audit_output = " ".join(run.stdout.split())
        if run.returncode:
            raise SystemExit(run.returncode)
        allowed_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
        for target in targets:
            if f"'{target}' does not depend on any axioms" in audit_output:
                continue
            found = re.search(rf"'{re.escape(target)}' depends on axioms: \[(.*?)\]", audit_output)
            if found is None or not set(found[1].split(', ')) <= allowed_axioms:
                raise SystemExit(f'Unexpected or missing axiom audit for {target}')
    print('Checked with one Lean worker, one CPU and a 4 GiB address-space limit.')
