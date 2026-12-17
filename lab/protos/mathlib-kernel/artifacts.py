"""Deterministically archive diagnostic logs without thousands of loose files."""
import gzip
from pathlib import Path
import tarfile


def archive_logs(root: Path):
    def clean(info):
        info.uid=info.gid=0
        info.uname=info.gname=''
        info.mtime=0
        return info
    with (root/'negative-logs.tar.gz').open('wb') as raw:
        with gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as compressed:
            with tarfile.open(fileobj=compressed,mode='w') as archive:
                for path in sorted((root/'negative-logs').iterdir()):
                    if path.is_file():archive.add(path,arcname=path.name,recursive=False,filter=clean)
