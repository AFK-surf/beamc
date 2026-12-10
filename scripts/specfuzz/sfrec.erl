%% Native records of a second module for the record cases of sfcases.erl:
%% an exported record and a private one.
-module(sfrec).
-export_record([pt]).
-record #pt{x, y = 0}.
-record #hid{a = 1}.
