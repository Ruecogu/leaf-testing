import LeafTesting.Integration.ExponentialPass
import LeafTesting.Information.InformationRoutes
import LeafTesting.Information.SimulatorBoundary

namespace C12.Aux
open Probe Protocol C12.Matrix
run_cmd do
  let common := [``restore,``eta_exists,``probe_integral,``prob_mean,``coupled_event,``switch_preserves,
    ``tape_law,``coupled_win,``actual_full,``ratio_dom,``density,``ratio_le]
  let banned := [``lem_probe,``fixed_policy,``compare_row,``failure_bound,``finite_fano,
    ``information,``avg_information,``dominated,``preassigned_event]
  OriginAudit.check ``via_ratio (common ++ [``path_event_ratio,``reference_event,``rho_le])
    (banned ++ [``fano_route,``leak_route])
  OriginAudit.check ``via_leakage (common ++ [``set_leak,``output_win,``decode_perm,``leak_event,
    ``leakage_bound,``random_operational,``realize_leak,``deterministic_best])
    (banned ++ [``fano_route,``path_event_ratio])
  OriginAudit.check ``via_fano (common ++ [``transcript_fano,``full_event,``zero_hinge,
    ``hinge_divergence,``chen_zero,``chen_bound,``binary_dpi,``fixed_tests,``tests_exact,
    ``delta_sup,``rho_le,``reference_event]) (banned ++ [``leak_route,``path_event_ratio])

end C12.Aux
