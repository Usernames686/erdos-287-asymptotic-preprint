import EcppCertificateRows000
import EcppCertificateRows006
import EcppCertificateRows012
import EcppCertificateRows018
import EcppCertificateRows024
import EcppCertificateRows030
import EcppCertificateRows036
import EcppCertificateRows042
import EcppCertificateRows048
import EcppCertificateRows054
import EcppCertificateRows060
import EcppCertificateRows066
import EcppCertificateRows072
import EcppCertificateRows078
import EcppCertificateRows084
import EcppCertificateRows090
import EcppCertificateRows096
import EcppCertificateRows102
import EcppCertificateRows108
import EcppCertificateRows114

namespace Erdos287.EcppChainNumbers

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem checkedIndex (i : Fin 115) : (rows[i.val]!).intEndpoints = true := by
  fin_cases i
  · exact checked000
  · exact checked001
  · exact checked002
  · exact checked003
  · exact checked004
  · exact checked005
  · exact checked006
  · exact checked007
  · exact checked008
  · exact checked009
  · exact checked010
  · exact checked011
  · exact checked012
  · exact checked013
  · exact checked014
  · exact checked015
  · exact checked016
  · exact checked017
  · exact checked018
  · exact checked019
  · exact checked020
  · exact checked021
  · exact checked022
  · exact checked023
  · exact checked024
  · exact checked025
  · exact checked026
  · exact checked027
  · exact checked028
  · exact checked029
  · exact checked030
  · exact checked031
  · exact checked032
  · exact checked033
  · exact checked034
  · exact checked035
  · exact checked036
  · exact checked037
  · exact checked038
  · exact checked039
  · exact checked040
  · exact checked041
  · exact checked042
  · exact checked043
  · exact checked044
  · exact checked045
  · exact checked046
  · exact checked047
  · exact checked048
  · exact checked049
  · exact checked050
  · exact checked051
  · exact checked052
  · exact checked053
  · exact checked054
  · exact checked055
  · exact checked056
  · exact checked057
  · exact checked058
  · exact checked059
  · exact checked060
  · exact checked061
  · exact checked062
  · exact checked063
  · exact checked064
  · exact checked065
  · exact checked066
  · exact checked067
  · exact checked068
  · exact checked069
  · exact checked070
  · exact checked071
  · exact checked072
  · exact checked073
  · exact checked074
  · exact checked075
  · exact checked076
  · exact checked077
  · exact checked078
  · exact checked079
  · exact checked080
  · exact checked081
  · exact checked082
  · exact checked083
  · exact checked084
  · exact checked085
  · exact checked086
  · exact checked087
  · exact checked088
  · exact checked089
  · exact checked090
  · exact checked091
  · exact checked092
  · exact checked093
  · exact checked094
  · exact checked095
  · exact checked096
  · exact checked097
  · exact checked098
  · exact checked099
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114

/-- Primality of the specific 1005-digit factor by kernel reduction of all 115 rows. -/
theorem candidate_prime : candidate.Prime := by
  apply candidate_prime_of_integer_checks
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hn : i < 115 := by simpa only [row_count] using hi
  simpa only [getElem!_pos rows i hi] using checkedIndex ⟨i, hn⟩

#print axioms candidate_prime

end Erdos287.EcppChainNumbers
