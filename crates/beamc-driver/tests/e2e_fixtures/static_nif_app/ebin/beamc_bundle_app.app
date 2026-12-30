{application, beamc_bundle_app,
 [{description, "beamc test fixture: an application with a static NIF"},
  {vsn, "1"},
  {modules, [beamc_bundle_nif]},
  {registered, []},
  {applications, [kernel, stdlib]}]}.
