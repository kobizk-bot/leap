#!/usr/bin/env bash
# ssh VM bash -s < vm-perf.sh: perf for every kernel installed on the VM (bench/window.py's build windows count with it),
# the running one and those it may boot next (a VM boots its newest after a resume, and so does a snapshot made of its
# disk): a kernel Ubuntu's upgrades installed has no tools until they are installed too, after the upgrade's own
# unfinished installs. Run before vm-setup.sh on every setup, and by the ten-minute duty on every running leap VM
# (lib.sh's vm_perf), so that a resumed VM gets them without its owner doing anything.
tools=$(for k in $(ls /boot | sed -n 's/^vmlinuz-//p'); do [ -x /usr/lib/linux-tools/$k/perf ] || echo linux-tools-$k; done)
[ -z "$tools" ] || { sudo DEBIAN_FRONTEND=noninteractive apt-get -f install -y -qq > /dev/null &&
  sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -qq $tools > /dev/null; } || echo "vm-perf: installing $tools failed" >&2
