import Cache.Requests

open Cache IO Hashing Requests System in
def main (args : List String) : IO Unit := CacheM.run do
  let roots ← parseArgs args
  let memo ← getHashMemo roots
  let hashMap ← memo.filterByRootModules roots.keys
  let parallel ← validateCurl
  validateLeanTar
  downloadFiles MATHLIBREPO hashMap false parallel (warnOnMissing := true)
  unpackCache hashMap false
