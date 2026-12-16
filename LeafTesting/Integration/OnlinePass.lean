import LeafTesting.Integration.UnifiedPass
import LeafTesting.UpperBound.SharedExpert
import LeafTesting.Marginal.Representative

namespace C12.Matrix.Ber
run_cmd do
  OriginAudit.check ``direct_family
    [``tables,``C12.Original.bernoulli_table,``predict,``D,``V,``fit_exists,``grouped,
     ``direct_limit,``direct_mean,``direct_fiber,``direct_legal,``Shared.simulate,``Shared.coin]
    [``key_draws,``public_draw,``Panels.public_draw,``exact_marginal,``Marginal.V]


end C12.Matrix.Ber
